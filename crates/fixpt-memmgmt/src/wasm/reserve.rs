//! Reservations, on WebAssembly (`docs/web.md`): none, since a linear
//! memory has no address space apart from what it commits; the segmented
//! heap's callers take that as the system refusing.

pub struct Reservation {
    base: *mut u8,
    len: usize,
}

impl Reservation {
    pub fn new(_len: usize) -> Option<Reservation> {
        None
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn base(&self) -> *mut u8 {
        self.base
    }

    pub fn commit(&mut self, _offset: usize, _len: usize) -> bool {
        false
    }

    pub fn write_word(&mut self, _offset: usize, _word: u64) {
        unreachable!("no reservation is made on WebAssembly")
    }
}

pub mod probe {
    /// WebAssembly's page.
    pub fn page() -> usize {
        super::super::pages::PAGE
    }

    pub fn can_map_writable(_len: usize) -> bool {
        false
    }
}
