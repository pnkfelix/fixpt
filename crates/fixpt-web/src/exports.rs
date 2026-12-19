//! What the module exports to the page (`web/fixpt.js`): a buffer the page
//! writes text into, and the calls that take it. The one place in this
//! crate that needs `unsafe`, and only for the attribute that gives an
//! exported function its name (`unsafe(no_mangle)`); no `unsafe` block.
//! The page writes into the buffer's bytes itself, between calls, from
//! outside the module, as a host writes any module's memory.
#![allow(unsafe_code)]

use std::cell::RefCell;

thread_local! {
    static INPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// The input buffer, made `len` bytes long (zeros): its address, for the
/// page to write `len` bytes of UTF-8 at. Valid until the next call here.
#[unsafe(no_mangle)]
pub extern "C" fn fixpt_web_buffer(len: usize) -> *mut u8 {
    INPUT.with(|b| {
        let mut b = b.borrow_mut();
        b.clear();
        b.resize(len, 0);
        b.as_mut_ptr()
    })
}

/// The buffer's first `len` bytes, as text.
fn input(len: usize) -> String {
    INPUT.with(|b| {
        let b = b.borrow();
        String::from_utf8_lossy(&b[..len.min(b.len())]).into_owned()
    })
}

/// A session on the machine the buffer names (empty: the default). 0 if
/// started, told by a `note` event; 1, and an `error` event, if not.
#[unsafe(no_mangle)]
pub extern "C" fn fixpt_web_start(len: usize) -> i32 {
    match crate::start(&input(len)) {
        Ok(m) => {
            crate::emit("note", &format!("fixpt {} — FX-26 on {m}, in WebAssembly", env!("CARGO_PKG_VERSION")));
            0
        }
        Err(e) => {
            crate::emit("error", &e);
            1
        }
    }
}

/// What to say about the buffer's text, an entry still being typed: one
/// `notes` event (`crate::notes`). 0 if told, 2 if there is no session.
#[unsafe(no_mangle)]
pub extern "C" fn fixpt_web_notes(len: usize) -> i32 {
    match crate::notes(&input(len)) {
        Ok(()) => 0,
        Err(e) => {
            crate::emit("error", &e);
            2
        }
    }
}

/// The buffer's text run in the session: 0 if every form ran, 1 if one
/// failed (told by an `error` event), 2 if there is no session.
#[unsafe(no_mangle)]
pub extern "C" fn fixpt_web_eval(len: usize) -> i32 {
    let ran = crate::eval(&input(len));
    if std::env::var_os("FIXPT_WASM_JIT_STATS").is_some() {
        let s = crate::jit_stats();
        eprintln!(
            "fixpt: {} words compiled to WebAssembly, {} bytes, {} kept; {} let go in {} sweeps; {} calls ran {} cells",
            s.compiled, s.bytes, s.live, s.evicted, s.sweeps, s.calls, s.steps
        );
        let stops: Vec<String> = crate::jit_stops(std::env::var("FIXPT_WASM_JIT_STATS").ok().and_then(|n| n.parse().ok()).filter(|&n| n > 1).unwrap_or(12)).into_iter().map(|(name, n)| format!("{name} {n}")).collect();
        if !stops.is_empty() {
            eprintln!("fixpt: compiled code stopped most at: {}", stops.join(", "));
        }
    }
    match ran {
        Ok(true) => 0,
        Ok(false) => 1,
        Err(e) => {
            crate::emit("error", &e);
            2
        }
    }
}
