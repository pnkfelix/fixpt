//! A file mapped into the heap (`mmap-file`, `TODO.md` §337, 2) read past
//! its end after another program cut it short: the kernel's `SIGBUS`. It
//! ends the run as a failure does, said, with `EX_SOFTWARE` (70), rather
//! than the process dying unexplained; nothing can be unwound from a
//! signal handler, so it is not a failure a program sees. A `SIGBUS`
//! anywhere else takes its default action, as before.
//!
//! The ranges watched are a fixed table of atomics, which the handler
//! reads without a lock, as a signal handler may.

use std::sync::atomic::{AtomicUsize, Ordering};

/// Watched ranges, `[start, end)` addresses each; 0 a free slot.
const SLOTS: usize = 256;
static STARTS: [AtomicUsize; SLOTS] = [const { AtomicUsize::new(0) }; SLOTS];
static ENDS: [AtomicUsize; SLOTS] = [const { AtomicUsize::new(0) }; SLOTS];

/// Addresses `start` to `end`, a file mapped: a `SIGBUS` there ends the
/// run, said. False if the table is full (the caller reads the file
/// instead).
pub fn watch(start: usize, end: usize) -> bool {
    install();
    for (s, e) in STARTS.iter().zip(&ENDS) {
        if s.compare_exchange(0, start, Ordering::SeqCst, Ordering::SeqCst).is_ok() {
            e.store(end, Ordering::SeqCst);
            return true;
        }
    }
    false
}

/// The range from `start` no longer watched.
pub fn unwatch(start: usize) {
    for (s, e) in STARTS.iter().zip(&ENDS) {
        if s.load(Ordering::SeqCst) == start {
            e.store(0, Ordering::SeqCst);
            s.store(0, Ordering::SeqCst);
        }
    }
}

fn install() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        // SAFETY: `sa` a `sigaction`, zeroed then set; the handler only
        // reads atomics, writes to the standard error and exits, which a
        // signal handler may.
        unsafe {
            let mut sa: libc::sigaction = std::mem::zeroed();
            sa.sa_sigaction = on_bus as *const () as usize;
            sa.sa_flags = libc::SA_SIGINFO;
            libc::sigemptyset(&mut sa.sa_mask);
            libc::sigaction(libc::SIGBUS, &sa, std::ptr::null_mut());
        }
    });
}

extern "C" fn on_bus(sig: libc::c_int, info: *mut libc::siginfo_t, _ctx: *mut libc::c_void) {
    // SAFETY: the kernel's siginfo for this signal.
    let at = unsafe { (*info).si_addr() } as usize;
    let watched = STARTS.iter().zip(&ENDS).any(|(s, e)| {
        let s = s.load(Ordering::SeqCst);
        s != 0 && (s..e.load(Ordering::SeqCst)).contains(&at)
    });
    if watched {
        const SAID: &[u8] = b"fixpt: a file mapped by `mmap-file` was cut short while it was read\n";
        // SAFETY: `write` and `_exit`, async-signal-safe.
        unsafe {
            libc::write(2, SAID.as_ptr().cast(), SAID.len());
            libc::_exit(70);
        }
    }
    // Not ours: the default action, which the faulting access, made again
    // on return, takes.
    // SAFETY: setting a signal's disposition, async-signal-safe.
    unsafe { libc::signal(sig, libc::SIG_DFL) };
}
