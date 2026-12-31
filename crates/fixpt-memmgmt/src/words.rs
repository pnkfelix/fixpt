//! A heap's words: a large range of address space, readable and writable
//! throughout, whose pages the system commits as they are first written.
//! Held as a slice, so that reading and writing a word costs what indexing
//! a `Vec` does.

/// `len` words at a fixed address, zero until written. Dropping them gives
/// the range back.
pub struct Words {
    pub(crate) base: *mut u64,
    pub(crate) len: usize,
}

// SAFETY: the words are plain memory owned by whoever holds this value.
unsafe impl Send for Words {}

impl Words {
    /// `len` words of address space, readable and writable, zero; or none,
    /// if the system refuses the range. Nothing is committed until written.
    pub fn new(len: usize) -> Option<Words> {
        let bytes = len.checked_mul(8)?.max(8);
        // SAFETY: an anonymous mapping, used only through this value.
        let p = unsafe {
            libc::mmap(std::ptr::null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE, -1, 0)
        };
        (p != libc::MAP_FAILED).then_some(Words { base: p as *mut u64, len })
    }

    /// The same, its first word's address a multiple of `align` bytes (a
    /// power of two, a multiple of the page): reserved `align` bytes longer,
    /// and what lies before the first such address and past the words
    /// given back. Or none, if the system refuses the range.
    pub fn new_aligned(len: usize, align: usize) -> Option<Words> {
        assert!(align.is_power_of_two() && align >= 4096, "an alignment of whole pages, a power of two");
        let bytes = len.checked_mul(8)?.max(8);
        let span = bytes.checked_add(align)?;
        // No swap reserved for it (`MAP_NORESERVE`): it is address space,
        // committed page by page as written. Linux's default heuristic
        // otherwise refuses a range larger than memory and swap together,
        // as in a container of a few gigabytes ("address space for the
        // heap").
        // SAFETY: an anonymous mapping, which only this function holds
        // until the part kept is given to the value made of it.
        let p = unsafe {
            libc::mmap(std::ptr::null_mut(), span, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE, -1, 0)
        };
        if p == libc::MAP_FAILED {
            return None;
        }
        let start = p as usize;
        let at = (start + align - 1) & !(align - 1);
        // Past the words, from the next page on.
        let past = (at + bytes + 4095) & !4095;
        let (head, tail) = (at - start, (start + span).saturating_sub(past));
        // SAFETY: the parts of the mapping just made before `at` and from
        // the page past the words kept, each whole pages (`align` a multiple
        // of the page), which nothing refers to.
        unsafe {
            if head > 0 {
                libc::munmap(p, head);
            }
            if tail > 0 {
                libc::munmap(past as *mut libc::c_void, tail);
            }
        }
        Some(Words { base: at as *mut u64, len })
    }

    /// The same, at address `at` exactly; or none, if the system will not
    /// put them there (something is there already, or the address is past
    /// what the process may map). Nothing there is replaced.
    pub fn new_at(len: usize, at: usize) -> Option<Words> {
        let bytes = len.checked_mul(8)?.max(8);
        #[cfg(target_os = "linux")]
        let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_FIXED_NOREPLACE;
        // Elsewhere the address is a hint, taken or not.
        #[cfg(not(target_os = "linux"))]
        let flags = libc::MAP_PRIVATE | libc::MAP_ANON;
        // SAFETY: an anonymous mapping, used only through this value; with
        // no `MAP_FIXED`, nothing already mapped is replaced.
        let p = unsafe { libc::mmap(at as *mut libc::c_void, bytes, libc::PROT_READ | libc::PROT_WRITE, flags, -1, 0) };
        if p == libc::MAP_FAILED {
            return None;
        }
        let w = Words { base: p as *mut u64, len };
        // A kernel that knows no `MAP_FIXED_NOREPLACE` takes it as a hint.
        (p as usize == at).then_some(w)
    }

    /// Ask the system to commit these words in huge pages (2 MiB on
    /// x86_64) where it can: a page first written costs one fault for 512
    /// of the usual size, and its translation one TLB entry. On Linux, where
    /// transparent huge pages are on for those that ask (`madvise`, as a
    /// rule); elsewhere, or if the system declines, nothing changes. Memory
    /// is committed 2 MiB at a time, so for a heap's words, written
    /// densely, not for a sparse table.
    pub fn prefer_huge_pages(&mut self) {
        #[cfg(target_os = "linux")]
        // SAFETY: advice on this mapping, which stays mapped and readable;
        // its contents are unchanged.
        unsafe {
            libc::madvise(self.base as *mut libc::c_void, self.len * 8, libc::MADV_HUGEPAGE)
        };
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The words, as a slice. Made by a raw slice reborrowed, not by
    /// `slice::from_raw_parts`, whose checks of its arguments a debug build
    /// makes at every call: some tenth of a debug build's time, since the
    /// heap makes the slice at nearly every word it reads or writes. What
    /// they check holds here once and for all (`new`, `new_at`).
    #[inline(always)]
    pub fn words(&self) -> &[u64] {
        // SAFETY: the mapping is `len` words from `base`, aligned (a page),
        // readable and writable throughout (an untouched page reads as zero),
        // and only this value hands out references to it, borrowed from it.
        unsafe { &*std::ptr::slice_from_raw_parts(self.base, self.len) }
    }

    /// Bytes `at..at + len` of the words, counted from their start, as a
    /// slice: a bloblet's suffix read in place, not a byte at a time. The
    /// heap's bytes are each word's from its low byte up
    /// (`Heap::bloblet_byte`), memory order on a little-endian machine only,
    /// so there only.
    #[cfg(target_endian = "little")]
    #[inline]
    pub fn bytes(&self, at: usize, len: usize) -> &[u8] {
        assert!(at.checked_add(len).is_some_and(|end| end <= self.len * 8), "within the words");
        // SAFETY: as for `words`: `len * 8` bytes from `base`, readable, and
        // a `u8` has no alignment or invalid values; within them (checked),
        // borrowed from `self`, so no `&mut` to them while it lives.
        unsafe { &*std::ptr::slice_from_raw_parts((self.base as *const u8).add(at), len) }
    }

    #[inline(always)]
    pub fn words_mut(&mut self) -> &mut [u64] {
        // SAFETY: as for `words`, and `&mut self` makes this the only
        // reference.
        unsafe { &mut *std::ptr::slice_from_raw_parts_mut(self.base, self.len) }
    }

    /// The words from `at` on, as many as `part` holds, made `file`'s
    /// bytes `part` (a slice of them), mapped privately from the file rather
    /// than copied: a page written afterwards is this process's own copy.
    /// Whole pages: `part` must start on one in the file and `at` in these
    /// words, and what the last page holds past `part` is the file's too.
    /// Writable or read-only as `writable` says ([`set_writable`]
    /// (Words::set_writable)). False, and nothing changed, where it cannot
    /// be: copy then.
    pub fn map_from(&mut self, at: usize, file: &crate::Mapped, part: &[u8], writable: bool) -> bool {
        let prot = if writable { libc::PROT_READ | libc::PROT_WRITE } else { libc::PROT_READ };
        self.map_part(at, file, part, prot, crate::mapped::Share::Private)
    }

    /// The words from `at` on made `file`'s bytes `part`, as
    /// [`map_from`](Words::map_from) makes them read-only, but the file's
    /// own pages, shared, on every system: a read past the end another
    /// program cut the file to is the kernel's `SIGBUS`, not the bytes it
    /// held, which a private mapping keeps on macOS (`mmap-file`,
    /// `crate::bus`). Never made writable ([`set_writable`]
    /// (Words::set_writable) would fail). False, and nothing changed,
    /// where it cannot be: copy then.
    pub fn map_shared_from(&mut self, at: usize, file: &crate::Mapped, part: &[u8]) -> bool {
        self.map_part(at, file, part, libc::PROT_READ, crate::mapped::Share::Shared)
    }

    fn map_part(&mut self, at: usize, file: &crate::Mapped, part: &[u8], prot: libc::c_int, share: crate::mapped::Share) -> bool {
        let page = crate::reserve::probe::page();
        let words = part.len().div_ceil(8);
        let bytes = part.len().div_ceil(page) * page;
        if at > self.len || words > self.len - at || (at * 8).checked_add(bytes).is_none_or(|e| e > self.len * 8) {
            return false;
        }
        // SAFETY: whole pages inside this mapping (checked above), which
        // `&mut self` holds no reference into while they are replaced; they
        // stay mapped and readable, so the slice over them stays valid.
        unsafe { file.map_over(part, self.base.add(at) as *mut u8, prot, share) }
    }

    /// The pages wholly within `range`, a file's ([`map_from`](Words::map_from)),
    /// this mapping's own again: anonymous, writable, zeros, the file's
    /// mapping there given back. False where it cannot be.
    pub fn map_anonymous(&mut self, range: std::ops::Range<usize>) -> bool {
        assert!(range.start <= range.end && range.end <= self.len, "within the words");
        let page = crate::reserve::probe::page();
        let (first, last) = ((range.start * 8).div_ceil(page) * page, range.end * 8 / page * page);
        if first >= last {
            return true;
        }
        let at = (self.base as *mut u8).wrapping_add(first);
        // SAFETY: whole pages inside this mapping, which `&mut self` holds
        // no reference into while they are replaced; a fixed mapping
        // replaces them, readable, so the slice over them stays valid.
        let p = unsafe { libc::mmap(at as *mut libc::c_void, last - first, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_FIXED, -1, 0) };
        p == at as *mut libc::c_void
    }

    /// The pages wholly within `range` made read-only, or writable again.
    /// Words read-only are read as before; writing one faults, which ends
    /// the process: for what nothing may write (the static area's immutable
    /// half). False where it cannot be.
    pub fn set_writable(&mut self, range: std::ops::Range<usize>, writable: bool) -> bool {
        assert!(range.start <= range.end && range.end <= self.len, "within the words");
        let page = crate::reserve::probe::page();
        let (first, last) = ((range.start * 8).div_ceil(page) * page, range.end * 8 / page * page);
        if first >= last {
            return true;
        }
        let prot = if writable { libc::PROT_READ | libc::PROT_WRITE } else { libc::PROT_READ };
        // SAFETY: whole pages inside this mapping; they stay mapped and
        // readable, so the slices over them stay valid.
        unsafe { libc::mprotect((self.base as *mut u8).add(first) as *mut libc::c_void, last - first, prot) == 0 }
    }

    /// Tell the system that the words in `range` hold nothing wanted: it may
    /// take their pages back, and they read as zero, or as they were, until
    /// written. For space a collection has emptied. Whole pages only; the
    /// rest of the range is left as it is.
    pub fn release(&mut self, range: std::ops::Range<usize>) {
        assert!(range.start <= range.end && range.end <= self.len, "within the words");
        let page = crate::reserve::probe::page();
        let (start, end) = (range.start * 8, range.end * 8);
        let first = start.div_ceil(page) * page;
        let last = end / page * page;
        if first < last {
            // SAFETY: whole pages inside this mapping, which `&mut self`
            // holds no reference into while this runs; they stay mapped
            // and readable, so the slice over them stays valid.
            unsafe { libc::madvise((self.base as *mut u8).add(first) as *mut libc::c_void, last - first, libc::MADV_FREE) };
        }
    }
}

impl Drop for Words {
    fn drop(&mut self) {
        // SAFETY: the mapping `new` made, of this many words.
        unsafe { libc::munmap(self.base as *mut libc::c_void, (self.len * 8).max(8)) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn words_start_zero_and_hold_what_is_written() {
        let mut w = Words::new(1 << 30).expect("8 GB of address space");
        assert_eq!(w.words()[12345], 0);
        w.words_mut()[12345] = 7;
        w.words_mut()[(1 << 30) - 1] = 9;
        assert_eq!(w.words()[12345], 7);
        assert_eq!(w.words()[(1 << 30) - 1], 9);
        w.release(0..1 << 20);
        let _ = w.words()[12345];
    }
}
