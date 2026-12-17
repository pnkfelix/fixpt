//! Memory from the system, for the heap: the second crate in the workspace
//! where `unsafe` is allowed, besides `fixpt-native` (the user's decision of
//! 2026-09-26). It sits below `fixpt-heap`, so that the heap can hold its
//! memory directly, at no cost per access; `fixpt-native` sits above it.
//!
//! Address space is reserved up front and never moves, so that a Value's
//! index is from a fixed base; pages are committed by the system as they
//! are first written (`tests/reserve.rs` measures how). Every `unsafe`
//! block says what it relies on. And the process's own accounts, which need
//! the system too: who allocates (`alloc_profile`), and where the time goes
//! (`phases`, its exit handler and signals).
//!
//! On WebAssembly (`docs/web.md`), what needs the system's memory calls
//! (`mmap`, `mprotect`, signals) is the same interface over the linear
//! memory, from `src/wasm/`: committed when taken, never executable.
#![allow(unsafe_code)]

pub mod aio;
pub mod alloc_profile;
#[cfg_attr(not(unix), path = "wasm/bus.rs")]
pub mod bus;
#[cfg_attr(not(unix), path = "wasm/exec.rs")]
pub mod exec;
pub mod lend;
#[cfg_attr(not(unix), path = "wasm/mapped.rs")]
pub mod mapped;
pub mod names;
#[cfg(not(unix))]
#[path = "wasm/pages.rs"]
pub mod pages;
pub mod phases;
#[cfg_attr(not(unix), path = "wasm/reserve.rs")]
pub mod reserve;
#[cfg_attr(not(unix), path = "wasm/words.rs")]
pub mod words;

pub use exec::ExecView;
pub use mapped::Mapped;
pub use words::Words;

/// This process's id, for names of its own (temporary files, a phase-times
/// file): the system's; on WebAssembly (`docs/web.md`), which has none, a
/// number made once from the clock, so that two runs sharing a directory
/// (a host's) still name their files apart.
pub fn pid() -> u32 {
    #[cfg(unix)]
    return std::process::id();
    #[cfg(not(unix))]
    {
        static PID: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
        *PID.get_or_init(|| std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| d.subsec_nanos() | 1))
    }
}
