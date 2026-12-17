//! Asynchronous I/O, completion-shaped (`TODO.md` §337, 7; the user's,
//! 2026-12-04: "jump straight to io_uring"): an operation is submitted, and
//! its completion taken later, when it is done. On Linux by io_uring,
//! written here on the system calls (no crate: the user's); elsewhere, and
//! where io_uring is turned off (`/proc/sys/kernel/io_uring_disabled`, a
//! container's seccomp, `FIXPT_NO_URING`), by `poll`, each operation tried
//! when its descriptor is ready, under the same interface.
//!
//! Every buffer the kernel reads or writes is this module's own, kept here
//! from submission until the operation's completion is taken: a read lands
//! in one and is given out as a `Vec`, a write's bytes are copied into one
//! first. So no caller can free, move or reuse memory an operation is still
//! using, and the interface is safe. (Zero-copy into a heap's pinned
//! bytevector is a later step, its own lending.) Dropping an `Aio` cancels
//! what is pending and waits until the kernel has let go of every buffer.
//!
//! Operations: `accept` on a listening socket, `recv` of at most `n` bytes
//! (none, the end), `send` of all of some bytes (a short send continued
//! here). No `SIGPIPE`: a send to a closed peer fails, `EPIPE`.

use fixpt_hash::HashMap;
use std::io;
#[cfg(unix)]
use std::os::fd::FromRawFd;
use std::os::fd::{AsRawFd, OwnedFd, RawFd};

/// An operation submitted, as its submitter knows it: never made but by
/// `submit`, so never one that was not.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Token(u64);

/// What an operation gave.
#[derive(Debug)]
pub enum Done {
    /// A connection, its socket.
    Accepted(OwnedFd),
    /// Bytes read, none at the end.
    Received(Vec<u8>),
    /// All the bytes written.
    Sent,
    Failed(io::Error),
    /// Cancelled before it was done (`Aio::cancel`).
    Cancelled,
}

/// What a pending operation is, and the buffer it owns; and its own copy
/// of the descriptor (`dup`), so that it never reads or writes another
/// that took a number its caller closed meanwhile.
enum Pending {
    Accept { fd: OwnedFd },
    Recv { fd: OwnedFd, buf: Box<[u8]> },
    /// `bytes` from `at` still to send.
    Send { fd: OwnedFd, bytes: Box<[u8]>, at: usize },
}

impl Pending {
    fn fd(&self) -> RawFd {
        match self {
            Pending::Accept { fd } | Pending::Recv { fd, .. } | Pending::Send { fd, .. } => fd.as_raw_fd(),
        }
    }
}

/// The completion queue: io_uring's, or `poll`'s.
pub struct Aio {
    #[cfg(target_os = "linux")]
    ring: Option<uring::Ring>,
    next: u64,
    pending: HashMap<u64, Pending>,
    /// Completions found, not yet taken.
    done: Vec<(Token, Done)>,
}

impl Default for Aio {
    fn default() -> Aio {
        Aio::new()
    }
}

impl Aio {
    /// io_uring where there is one, unless `FIXPT_NO_URING` is set; else
    /// `poll`.
    pub fn new() -> Aio {
        Aio::with(std::env::var_os("FIXPT_NO_URING").is_none())
    }

    /// io_uring if `uring` and there is one; else `poll`.
    pub fn with(uring: bool) -> Aio {
        #[cfg(not(target_os = "linux"))]
        let _ = uring;
        Aio {
            #[cfg(target_os = "linux")]
            ring: if uring { uring::Ring::new(64).ok() } else { None },
            next: 1,
            pending: HashMap::default(),
            done: Vec::new(),
        }
    }

    /// Whether this one is io_uring's.
    pub fn is_uring(&self) -> bool {
        #[cfg(target_os = "linux")]
        return self.ring.is_some();
        #[cfg(not(target_os = "linux"))]
        false
    }

    /// How many operations are pending.
    pub fn pending(&self) -> usize {
        self.pending.len()
    }

    fn token(&mut self) -> u64 {
        let t = self.next;
        self.next += 1;
        t
    }

    /// A connection on listening socket `fd` accepted, when one comes.
    pub fn accept(&mut self, fd: &OwnedFd) -> Token {
        self.submit_with(fd, |fd| Pending::Accept { fd })
    }

    /// At most `max` bytes read from socket `fd`, when some come (none at
    /// its end).
    pub fn recv(&mut self, fd: &OwnedFd, max: usize) -> Token {
        self.submit_with(fd, |fd| Pending::Recv { fd, buf: vec![0; max.max(1)].into_boxed_slice() })
    }

    /// All of `bytes` written to socket `fd`.
    pub fn send(&mut self, fd: &OwnedFd, bytes: &[u8]) -> Token {
        self.submit_with(fd, |fd| Pending::Send { fd, bytes: bytes.into(), at: 0 })
    }

    /// The operation `make` makes of a copy of `fd`, submitted.
    fn submit_with(&mut self, fd: &OwnedFd, make: impl FnOnce(OwnedFd) -> Pending) -> Token {
        match fd.try_clone() {
            Ok(own) => self.submit(make(own)),
            Err(e) => {
                let t = self.token();
                self.done.push((Token(t), Done::Failed(e)));
                Token(t)
            }
        }
    }

    fn submit(&mut self, p: Pending) -> Token {
        let t = self.token();
        #[cfg(target_os = "linux")]
        if let Some(ring) = &mut self.ring {
            if let Err(e) = ring.push(t, &p) {
                self.done.push((Token(t), Done::Failed(e)));
                return Token(t);
            }
        } else {
            set_nonblocking(p.fd());
        }
        #[cfg(not(target_os = "linux"))]
        set_nonblocking(p.fd());
        self.pending.insert(t, p);
        Token(t)
    }

    /// Operation `t` cancelled, if it is pending: its completion, when
    /// taken, `Cancelled` (or what it did, if it was done first).
    pub fn cancel(&mut self, t: Token) {
        if !self.pending.contains_key(&t.0) {
            return;
        }
        #[cfg(target_os = "linux")]
        if let Some(ring) = &mut self.ring {
            let _ = ring.cancel(t.0);
            return;
        }
        self.pending.remove(&t.0);
        self.done.push((t, Done::Cancelled));
    }

    /// What to wait on for a completion: descriptors and the events to
    /// wait for on each (`poll`'s), none if nothing is pending.
    pub fn wait_fds(&self) -> Vec<(RawFd, i16)> {
        if self.pending.is_empty() {
            return Vec::new();
        }
        #[cfg(target_os = "linux")]
        if let Some(ring) = &self.ring {
            return vec![(ring.event_fd(), libc::POLLIN)];
        }
        self.pending
            .values()
            .map(|p| (p.fd(), if matches!(p, Pending::Send { .. }) { libc::POLLOUT } else { libc::POLLIN }))
            .collect()
    }

    /// Waiting at most `ms` milliseconds (`-1`: as long as it takes) until
    /// a completion may be there to take, if anything is pending: for a
    /// caller that waits on nothing else (a scheduler waits on these
    /// descriptors among its own, `wait_fds`).
    pub fn wait(&self, ms: i32) {
        let mut ps: Vec<libc::pollfd> = self.wait_fds().into_iter().map(|(fd, events)| libc::pollfd { fd, events, revents: 0 }).collect();
        if ps.is_empty() || !self.done.is_empty() {
            return;
        }
        // SAFETY: `ps` holds `ps.len()` `pollfd`s, valid for the call.
        unsafe { libc::poll(ps.as_mut_ptr(), ps.len() as libc::nfds_t, ms) };
    }

    /// The completions there are now, none waited for.
    pub fn take(&mut self) -> Vec<(Token, Done)> {
        #[cfg(target_os = "linux")]
        if self.ring.is_some() {
            self.reap_ring();
            return std::mem::take(&mut self.done);
        }
        let ready: Vec<u64> = self.pending.keys().copied().collect();
        for t in ready {
            let Some(p) = self.pending.get_mut(&t) else { continue };
            if let Some(d) = try_now(p) {
                self.pending.remove(&t);
                self.done.push((Token(t), d));
            }
        }
        std::mem::take(&mut self.done)
    }

    /// The ring's completions taken: a short send submitted again for the
    /// rest.
    #[cfg(target_os = "linux")]
    fn reap_ring(&mut self) {
        let Some(ring) = &mut self.ring else { return };
        let mut again = Vec::new();
        for (t, res) in ring.reap() {
            let Some(p) = self.pending.remove(&t) else { continue };
            let d = match p {
                _ if res == -libc::ECANCELED => Done::Cancelled,
                _ if res < 0 => Done::Failed(io::Error::from_raw_os_error(-res)),
                // SAFETY: the kernel's new descriptor, owned by no one else.
                Pending::Accept { .. } => Done::Accepted(unsafe { OwnedFd::from_raw_fd(res) }),
                Pending::Recv { buf, .. } => Done::Received(buf[..res as usize].to_vec()),
                Pending::Send { fd, bytes, at } => {
                    let at = at + res as usize;
                    if at < bytes.len() && res > 0 {
                        again.push((t, Pending::Send { fd, bytes, at }));
                        continue;
                    }
                    Done::Sent
                }
            };
            self.done.push((Token(t), d));
        }
        for (t, p) in again {
            match ring.push(t, &p) {
                Ok(()) => {
                    self.pending.insert(t, p);
                }
                Err(e) => self.done.push((Token(t), Done::Failed(e))),
            }
        }
    }
}

impl Drop for Aio {
    /// What is pending cancelled, and its completions waited for, so that
    /// no buffer is freed while the kernel may still use it.
    fn drop(&mut self) {
        #[cfg(target_os = "linux")]
        if let Some(ring) = &mut self.ring {
            for &t in self.pending.keys() {
                let _ = ring.cancel(t);
            }
            while !self.pending.is_empty() {
                ring.wait_one();
                for (t, _) in ring.reap() {
                    self.pending.remove(&t);
                }
            }
        }
    }
}

/// `fd` made non-blocking, for `poll`'s tries.
fn set_nonblocking(fd: RawFd) {
    // SAFETY: `fcntl` on a descriptor the caller holds open; no memory.
    unsafe {
        let flags = libc::fcntl(fd, libc::F_GETFL);
        if flags >= 0 {
            libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK);
        }
    }
}

/// `poll`'s: pending operation `p` tried now; its completion if it would
/// not wait.
fn try_now(p: &mut Pending) -> Option<Done> {
    let would_wait = |e: &io::Error| matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted);
    let raw = p.fd();
    match p {
        // No sockets on WebAssembly (`docs/web.md`): an accept fails.
        #[cfg(not(unix))]
        Pending::Accept { .. } => Some(Done::Failed(io::Error::new(io::ErrorKind::Unsupported, "no sockets here"))),
        #[cfg(unix)]
        Pending::Accept { .. } => {
            // SAFETY: `accept` on a listening descriptor; no address asked.
            let r = unsafe { libc::accept(raw, std::ptr::null_mut(), std::ptr::null_mut()) };
            if r >= 0 {
                set_cloexec(r);
                // SAFETY: the kernel's new descriptor, owned by no one else.
                return Some(Done::Accepted(unsafe { OwnedFd::from_raw_fd(r) }));
            }
            let e = io::Error::last_os_error();
            (!would_wait(&e)).then_some(Done::Failed(e))
        }
        Pending::Recv { buf, .. } => {
            // SAFETY: `buf` is this operation's, `buf.len()` bytes.
            let r = unsafe { libc::recv(raw, buf.as_mut_ptr().cast(), buf.len(), 0) };
            if r >= 0 {
                return Some(Done::Received(buf[..r as usize].to_vec()));
            }
            let e = io::Error::last_os_error();
            (!would_wait(&e)).then_some(Done::Failed(e))
        }
        Pending::Send { bytes, at, .. } => loop {
            if *at == bytes.len() {
                return Some(Done::Sent);
            }
            let rest = &bytes[*at..];
            // SAFETY: `rest` is this operation's bytes.
            let r = unsafe { libc::send(raw, rest.as_ptr().cast(), rest.len(), NO_SIGPIPE) };
            if r >= 0 {
                *at += r as usize;
                continue;
            }
            let e = io::Error::last_os_error();
            return (!would_wait(&e)).then_some(Done::Failed(e));
        },
    }
}

#[cfg(unix)]
fn set_cloexec(fd: RawFd) {
    // SAFETY: `fcntl` on a descriptor just made; no memory.
    unsafe { libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) };
}

/// A send's flags: no `SIGPIPE` (Linux's flag; the Mac's is the socket's,
/// `no_sigpipe`).
#[cfg(target_os = "linux")]
const NO_SIGPIPE: libc::c_int = libc::MSG_NOSIGNAL;
#[cfg(not(target_os = "linux"))]
const NO_SIGPIPE: libc::c_int = 0;

/// Socket `fd` made never to raise `SIGPIPE` where the flag of a send
/// cannot say so (the Mac); nothing on Linux.
pub fn no_sigpipe(fd: &OwnedFd) {
    #[cfg(all(unix, not(target_os = "linux")))]
    {
        let one: libc::c_int = 1;
        // SAFETY: a socket option of an `int`, given its size.
        unsafe {
            libc::setsockopt(fd.as_raw_fd(), libc::SOL_SOCKET, libc::SO_NOSIGPIPE, (&one as *const libc::c_int).cast(), std::mem::size_of::<libc::c_int>() as libc::socklen_t)
        };
    }
    #[cfg(any(target_os = "linux", not(unix)))]
    let _ = fd;
}

#[cfg(target_os = "linux")]
mod uring {
    //! io_uring, on its three system calls: the rings mapped, an entry
    //! pushed and submitted at once, completions reaped; an eventfd
    //! registered, readable when one has come, which a `poll` waits on.
    use super::Pending;
    use std::io;
    use std::os::fd::{AsRawFd as _, FromRawFd, OwnedFd, RawFd};
    use std::sync::atomic::{AtomicU32, Ordering};

    const OP_ACCEPT: u8 = 13;
    const OP_ASYNC_CANCEL: u8 = 14;
    const OP_SEND: u8 = 26;
    const OP_RECV: u8 = 27;
    const OFF_SQ_RING: i64 = 0;
    const OFF_CQ_RING: i64 = 0x800_0000;
    const OFF_SQES: i64 = 0x1000_0000;
    const REGISTER_EVENTFD: u32 = 4;
    const ENTER_GETEVENTS: u32 = 1;
    /// A cancellation's own completion, told apart from an operation's.
    const CANCEL_BIT: u64 = 1 << 63;

    #[repr(C)]
    #[derive(Default)]
    struct SqOffsets {
        head: u32,
        tail: u32,
        ring_mask: u32,
        ring_entries: u32,
        flags: u32,
        dropped: u32,
        array: u32,
        resv1: u32,
        user_addr: u64,
    }

    #[repr(C)]
    #[derive(Default)]
    struct CqOffsets {
        head: u32,
        tail: u32,
        ring_mask: u32,
        ring_entries: u32,
        overflow: u32,
        cqes: u32,
        flags: u32,
        resv1: u32,
        user_addr: u64,
    }

    #[repr(C)]
    #[derive(Default)]
    struct Params {
        sq_entries: u32,
        cq_entries: u32,
        flags: u32,
        sq_thread_cpu: u32,
        sq_thread_idle: u32,
        features: u32,
        wq_fd: u32,
        resv: [u32; 3],
        sq_off: SqOffsets,
        cq_off: CqOffsets,
    }

    #[repr(C)]
    struct Sqe {
        opcode: u8,
        flags: u8,
        ioprio: u16,
        fd: i32,
        off: u64,
        addr: u64,
        len: u32,
        op_flags: u32,
        user_data: u64,
        buf_index: u16,
        personality: u16,
        splice_fd_in: i32,
        addr3: u64,
        pad: u64,
    }

    #[repr(C)]
    struct Cqe {
        user_data: u64,
        res: i32,
        flags: u32,
    }

    const _: () = assert!(std::mem::size_of::<Params>() == 120);
    const _: () = assert!(std::mem::size_of::<Sqe>() == 64);
    const _: () = assert!(std::mem::size_of::<Cqe>() == 16);

    /// A mapping of the ring's memory, unmapped when dropped.
    struct Map {
        ptr: *mut u8,
        len: usize,
    }

    impl Map {
        fn new(fd: RawFd, len: usize, off: i64) -> io::Result<Map> {
            // SAFETY: a shared mapping of the ring's own memory, as
            // io_uring's documentation says, used only through `Ring`.
            let p = unsafe { libc::mmap(std::ptr::null_mut(), len, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_SHARED | libc::MAP_POPULATE, fd, off) };
            if p == libc::MAP_FAILED {
                return Err(io::Error::last_os_error());
            }
            Ok(Map { ptr: p.cast(), len })
        }

        /// The `u32` at byte `off`, shared with the kernel.
        fn atomic(&self, off: u32) -> &AtomicU32 {
            assert!(off as usize + 4 <= self.len);
            // SAFETY: within the mapping, which lives as long as `self`,
            // aligned (the kernel's offsets are), and only ever accessed
            // atomically by both sides.
            unsafe { &*self.ptr.add(off as usize).cast::<AtomicU32>() }
        }
    }

    impl Drop for Map {
        fn drop(&mut self) {
            // SAFETY: the mapping `new` made.
            unsafe { libc::munmap(self.ptr.cast(), self.len) };
        }
    }

    pub(super) struct Ring {
        fd: OwnedFd,
        event: OwnedFd,
        sq: Map,
        cq: Map,
        sqes: Map,
        p: Params,
    }

    impl Ring {
        pub(super) fn new(entries: u32) -> io::Result<Ring> {
            let mut p = Params::default();
            // SAFETY: `io_uring_setup`, given its parameters to fill.
            let fd = unsafe { libc::syscall(libc::SYS_io_uring_setup, entries, &mut p as *mut Params) };
            if fd < 0 {
                return Err(io::Error::last_os_error());
            }
            // SAFETY: the ring's descriptor, just made, owned here.
            let fd = unsafe { OwnedFd::from_raw_fd(fd as RawFd) };
            let sq = Map::new(fd.as_raw_fd(), p.sq_off.array as usize + p.sq_entries as usize * 4, OFF_SQ_RING)?;
            let cq = Map::new(fd.as_raw_fd(), p.cq_off.cqes as usize + p.cq_entries as usize * std::mem::size_of::<Cqe>(), OFF_CQ_RING)?;
            let sqes = Map::new(fd.as_raw_fd(), p.sq_entries as usize * std::mem::size_of::<Sqe>(), OFF_SQES)?;
            // SAFETY: `eventfd` makes a descriptor; no memory.
            let e = unsafe { libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK) };
            if e < 0 {
                return Err(io::Error::last_os_error());
            }
            // SAFETY: the eventfd's descriptor, just made, owned here.
            let event = unsafe { OwnedFd::from_raw_fd(e) };
            let efd: i32 = event.as_raw_fd();
            // SAFETY: `io_uring_register` of one eventfd, given by address.
            let r = unsafe { libc::syscall(libc::SYS_io_uring_register, fd.as_raw_fd(), REGISTER_EVENTFD, &efd as *const i32, 1u32) };
            if r < 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(Ring { fd, event, sq, cq, sqes, p })
        }

        pub(super) fn event_fd(&self) -> RawFd {
            self.event.as_raw_fd()
        }

        /// An entry for operation `t`, `p`, pushed and submitted.
        pub(super) fn push(&mut self, t: u64, p: &Pending) -> io::Result<()> {
            let fd = p.fd();
            let (opcode, addr, len, op_flags) = match p {
                Pending::Accept { .. } => (OP_ACCEPT, 0, 0, libc::SOCK_CLOEXEC as u32),
                Pending::Recv { buf, .. } => (OP_RECV, buf.as_ptr() as u64, buf.len() as u32, 0),
                Pending::Send { bytes, at, .. } => {
                    let rest = &bytes[*at..];
                    (OP_SEND, rest.as_ptr() as u64, rest.len() as u32, libc::MSG_NOSIGNAL as u32)
                }
            };
            self.enter(Sqe { opcode, flags: 0, ioprio: 0, fd, off: 0, addr, len, op_flags, user_data: t, buf_index: 0, personality: 0, splice_fd_in: 0, addr3: 0, pad: 0 })
        }

        /// Operation `t` asked to be cancelled.
        pub(super) fn cancel(&mut self, t: u64) -> io::Result<()> {
            self.enter(Sqe { opcode: OP_ASYNC_CANCEL, flags: 0, ioprio: 0, fd: -1, off: 0, addr: t, len: 0, op_flags: 0, user_data: t | CANCEL_BIT, buf_index: 0, personality: 0, splice_fd_in: 0, addr3: 0, pad: 0 })
        }

        /// `sqe` written at the queue's tail and submitted.
        fn enter(&mut self, sqe: Sqe) -> io::Result<()> {
            let mask = self.sq.atomic(self.p.sq_off.ring_mask).load(Ordering::Relaxed);
            let tail = self.sq.atomic(self.p.sq_off.tail).load(Ordering::Relaxed);
            let head = self.sq.atomic(self.p.sq_off.head).load(Ordering::Acquire);
            if tail.wrapping_sub(head) >= self.p.sq_entries {
                return Err(io::Error::other("io_uring: the submission queue is full"));
            }
            let i = tail & mask;
            // SAFETY: entry `i` of the entries' mapping, which the kernel
            // reads only once the tail is past it.
            unsafe { self.sqes.ptr.cast::<Sqe>().add(i as usize).write(sqe) };
            self.sq.atomic(self.p.sq_off.array + 4 * i).store(i, Ordering::Relaxed);
            self.sq.atomic(self.p.sq_off.tail).store(tail.wrapping_add(1), Ordering::Release);
            loop {
                // SAFETY: `io_uring_enter` of the ring, one to submit.
                let r = unsafe { libc::syscall(libc::SYS_io_uring_enter, self.fd.as_raw_fd(), 1u32, 0u32, 0u32, std::ptr::null::<u8>(), 0usize) };
                if r >= 0 {
                    return Ok(());
                }
                let e = io::Error::last_os_error();
                if e.kind() != io::ErrorKind::Interrupted {
                    return Err(e);
                }
            }
        }

        /// The completions come: each operation's and its result, a
        /// cancellation's own left out. The eventfd emptied first, so that
        /// one coming after is announced again.
        pub(super) fn reap(&mut self) -> Vec<(u64, i32)> {
            let mut n: u64 = 0;
            // SAFETY: a read of the eventfd's 8 bytes into `n`.
            unsafe { libc::read(self.event.as_raw_fd(), (&mut n as *mut u64).cast(), 8) };
            let mask = self.cq.atomic(self.p.cq_off.ring_mask).load(Ordering::Relaxed);
            let mut head = self.cq.atomic(self.p.cq_off.head).load(Ordering::Relaxed);
            let tail = self.cq.atomic(self.p.cq_off.tail).load(Ordering::Acquire);
            let mut out = Vec::new();
            while head != tail {
                let at = self.p.cq_off.cqes as usize + (head & mask) as usize * std::mem::size_of::<Cqe>();
                assert!(at + std::mem::size_of::<Cqe>() <= self.cq.len);
                // SAFETY: a completion the kernel wrote before its tail,
                // within the mapping.
                let c = unsafe { self.cq.ptr.add(at).cast::<Cqe>().read() };
                if c.user_data & CANCEL_BIT == 0 {
                    out.push((c.user_data, c.res));
                }
                head = head.wrapping_add(1);
            }
            self.cq.atomic(self.p.cq_off.head).store(head, Ordering::Release);
            out
        }

        /// Waiting until a completion has come.
        pub(super) fn wait_one(&mut self) {
            // SAFETY: `io_uring_enter` of the ring, none to submit, one
            // completion waited for.
            unsafe { libc::syscall(libc::SYS_io_uring_enter, self.fd.as_raw_fd(), 0u32, 1u32, ENTER_GETEVENTS, std::ptr::null::<u8>(), 0usize) };
        }
    }
}
