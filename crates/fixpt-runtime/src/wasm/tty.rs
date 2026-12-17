//! The standard input and the terminal, on WebAssembly (`docs/web.md`):
//! the same interface as `src/tty.rs`, with no terminal and no other
//! process. The standard input is what the host gives WASI's `fd_read`
//! (a page gives none: a REPL there reads from the page, not from here).

/// Bytes read from the standard input into `buf`: how many, 0 at its end.
pub fn read(buf: &mut [u8]) -> std::io::Result<usize> {
    use std::io::Read as _;
    std::io::stdin().read(buf)
}

/// Whether a read would not block: always, as a read here never waits
/// (the host has the bytes or the end).
pub fn ready(_ms: i32) -> bool {
    true
}

pub fn is_terminal() -> bool {
    false
}

fn no_terminal() -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::Unsupported, "no terminal on WebAssembly")
}

pub fn raw() -> std::io::Result<()> {
    Err(no_terminal())
}

pub fn restore() -> std::io::Result<bool> {
    Ok(false)
}

pub fn size() -> std::io::Result<(u16, u16)> {
    Err(no_terminal())
}

/// No processes are started here (`Command::spawn` fails first).
pub fn new_session(_command: &mut std::process::Command) {}

pub fn signal_group(_pid: u32, _sig: i32) {}

pub fn ready_any(_fds: &[libc::c_int], _ms: i32) -> bool {
    true
}

pub fn set_nonblocking(_fd: libc::c_int) {}

pub fn wait_ended(_pid: u32) {}
