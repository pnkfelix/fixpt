//! Executable views, on WebAssembly (`docs/web.md`): none. A module cannot
//! jump into its own memory; code made at run time becomes a module of its
//! own, which the page instantiates. So every request is refused, and the
//! machines that would run machine code are not offered.

use crate::Words;
use std::io;
use std::ops::Range;

pub struct ExecView {
    _private: (),
}

impl Words {
    pub fn exec_view(&mut self, _range: Range<usize>) -> io::Result<ExecView> {
        Err(io::Error::new(io::ErrorKind::Unsupported, "no executable memory on WebAssembly"))
    }
}

impl ExecView {
    pub fn exec_address(&self, _rw: usize) -> usize {
        unreachable!("no executable view on WebAssembly")
    }

    pub fn distance(&self) -> u64 {
        unreachable!("no executable view on WebAssembly")
    }

    pub fn map_from(&self, _rw: usize, _file: &crate::Mapped, _part: &[u8]) -> bool {
        false
    }

    pub fn flush(&self, _rw: usize, _len: usize) {}
}
