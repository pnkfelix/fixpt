//! A heap's words, on WebAssembly (`docs/web.md`): the same interface as
//! the system's (`src/words.rs`), on memory taken from the linear memory
//! (`super::pages`). What the system does lazily is done at once or not at
//! all here: the words are committed when taken, nothing is mapped from a
//! file (`map_from` declines, and the caller copies), nothing is made
//! read-only (`set_writable` declines), and released words keep what they
//! held, as the system may let them.

use super::pages;

/// `len` words at a fixed address, zero until written.
pub struct Words {
    pub(crate) base: *mut u64,
    pub(crate) len: usize,
}

// SAFETY: the words are plain memory owned by whoever holds this value.
unsafe impl Send for Words {}

impl Words {
    /// `len` words, zero; or none, if the memory cannot grow so far.
    pub fn new(len: usize) -> Option<Words> {
        Words::new_aligned_bytes(len, pages::PAGE)
    }

    /// The same, the first word's address a multiple of `align` bytes.
    pub fn new_aligned(len: usize, align: usize) -> Option<Words> {
        assert!(align.is_power_of_two() && align >= 4096, "an alignment of whole pages, a power of two");
        Words::new_aligned_bytes(len, align)
    }

    fn new_aligned_bytes(len: usize, align: usize) -> Option<Words> {
        let bytes = len.checked_mul(8)?.max(8);
        let at = pages::take(bytes, align)?;
        Some(Words { base: at as *mut u64, len })
    }

    /// At a fixed address: never, in a linear memory others grow too.
    pub fn new_at(_len: usize, _at: usize) -> Option<Words> {
        None
    }

    /// No huge pages here.
    pub fn prefer_huge_pages(&mut self) {}

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub fn words(&self) -> &[u64] {
        // SAFETY: `len` words from `base`, taken for this value alone,
        // aligned, and every one readable and writable.
        unsafe { &*std::ptr::slice_from_raw_parts(self.base, self.len) }
    }

    /// Bytes `at..at + len` of the words, as a slice (little-endian, as
    /// WebAssembly is).
    #[inline]
    pub fn bytes(&self, at: usize, len: usize) -> &[u8] {
        assert!(at.checked_add(len).is_some_and(|end| end <= self.len * 8), "within the words");
        // SAFETY: as for `words`, within them (checked).
        unsafe { &*std::ptr::slice_from_raw_parts((self.base as *const u8).add(at), len) }
    }

    #[inline(always)]
    pub fn words_mut(&mut self) -> &mut [u64] {
        // SAFETY: as for `words`, and `&mut self` makes this the only one.
        unsafe { &mut *std::ptr::slice_from_raw_parts_mut(self.base, self.len) }
    }

    /// Nothing is mapped from a file here: the caller copies.
    pub fn map_from(&mut self, _at: usize, _file: &crate::Mapped, _part: &[u8], _writable: bool) -> bool {
        false
    }

    /// Nor shared from one: the caller copies.
    pub fn map_shared_from(&mut self, _at: usize, _file: &crate::Mapped, _part: &[u8]) -> bool {
        false
    }

    /// The words in `range` zero again.
    pub fn map_anonymous(&mut self, range: std::ops::Range<usize>) -> bool {
        assert!(range.start <= range.end && range.end <= self.len, "within the words");
        self.words_mut()[range].fill(0);
        true
    }

    /// Nothing is made read-only here.
    pub fn set_writable(&mut self, range: std::ops::Range<usize>, _writable: bool) -> bool {
        assert!(range.start <= range.end && range.end <= self.len, "within the words");
        false
    }

    /// The words in `range` hold nothing wanted: kept as they are, as the
    /// system may keep them.
    pub fn release(&mut self, range: std::ops::Range<usize>) {
        assert!(range.start <= range.end && range.end <= self.len, "within the words");
    }
}

impl Drop for Words {
    fn drop(&mut self) {
        pages::give_back(self.base as usize, (self.len * 8).max(8));
    }
}
