//! A file's bytes, on WebAssembly (`docs/web.md`): read into memory, as
//! there is nothing to map them with. `can_map` is never true, so nothing
//! asks to map a part of them elsewhere.

use std::io;

pub struct Mapped {
    bytes: Vec<u8>,
}

impl Mapped {
    pub fn open(path: &std::path::Path) -> io::Result<Mapped> {
        Ok(Mapped { bytes: std::fs::read(path)? })
    }

    pub fn from_file(mut f: std::fs::File, _whole: bool) -> io::Result<Mapped> {
        use std::io::Read as _;
        let mut bytes = Vec::new();
        f.read_to_end(&mut bytes)?;
        Ok(Mapped { bytes })
    }

    /// Bytes given, as if read from a file: what a page hands the runtime.
    pub fn from_bytes(bytes: Vec<u8>) -> Mapped {
        Mapped { bytes }
    }

    pub fn can_map(&self, _part: &[u8]) -> bool {
        false
    }
}

impl std::ops::Deref for Mapped {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.bytes
    }
}
