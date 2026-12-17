//! WebAssembly's memory, for the heap's words (`docs/web.md`): one linear
//! memory, grown in 64 KiB pages, never shrunk, and zero where it is new.
//! There is no address space to reserve apart from what is committed, so a
//! range is taken by growing the memory (`memory.grow`), whose new pages
//! the engine promises are zero, and given back to a list of free ranges
//! here, from which a later request of no more is taken, zeroed again. The
//! allocator under `std` grows the same memory for itself; each takes only
//! what its own growth gave it.

use std::sync::Mutex;

/// A WebAssembly page.
pub const PAGE: usize = 64 * 1024;

/// Ranges given back, `(start, bytes)`, each whole pages.
static FREE: Mutex<Vec<(usize, usize)>> = Mutex::new(Vec::new());

/// `bytes` of memory, whole pages, at a multiple of `align` (a power of
/// two), zero; or none, if the memory cannot grow that far. Reused from a
/// range given back if one is large enough, else grown.
pub fn take(bytes: usize, align: usize) -> Option<usize> {
    let bytes = bytes.checked_next_multiple_of(PAGE)?.max(PAGE);
    let align = align.max(PAGE);
    {
        let mut free = FREE.lock().expect("not poisoned");
        let fits = |&(s, b): &(usize, usize)| s.next_multiple_of(align).checked_add(bytes).is_some_and(|e| e <= s + b);
        if let Some(i) = free.iter().position(fits) {
            let (s, b) = free.swap_remove(i);
            let at = s.next_multiple_of(align);
            if at > s {
                free.push((s, at - s));
            }
            if at + bytes < s + b {
                free.push((at + bytes, s + b - at - bytes));
            }
            // SAFETY: a range of this module's, given back, which nothing
            // else refers into until it is handed out here.
            unsafe { std::ptr::write_bytes(at as *mut u8, 0, bytes) };
            return Some(at);
        }
    }
    let at = grow(bytes, align);
    if std::env::var_os("FIXPT_WASM_PAGES").is_some() {
        eprintln!("fixpt: pages: {} MB grown for a range of {} MB", memory_bytes() >> 20, bytes >> 20);
    }
    at
}

/// The memory's size now, in bytes.
pub fn memory_bytes() -> usize {
    #[cfg(target_family = "wasm")]
    return core::arch::wasm32::memory_size(0) * PAGE;
    #[cfg(not(target_family = "wasm"))]
    0
}

/// A range [`take`] handed out, given back.
pub fn give_back(start: usize, bytes: usize) {
    let bytes = bytes.next_multiple_of(PAGE).max(PAGE);
    FREE.lock().expect("not poisoned").push((start, bytes));
}

#[cfg(target_family = "wasm")]
fn grow(bytes: usize, align: usize) -> Option<usize> {
    // Room to align wherever the growth lands (the allocator grows the
    // same memory): the pages before the aligned start, and past the
    // range, given back.
    let span = bytes.checked_add(align - PAGE)?;
    let old = core::arch::wasm32::memory_grow(0, span / PAGE);
    if old == usize::MAX {
        return None;
    }
    let start = old * PAGE;
    let at = start.next_multiple_of(align);
    if at > start {
        give_back(start, at - start);
    }
    if start + span > at + bytes {
        give_back(at + bytes, start + span - at - bytes);
    }
    Some(at)
}

/// Not WebAssembly (this module's tests, on the host): from the allocator.
#[cfg(not(target_family = "wasm"))]
fn grow(bytes: usize, align: usize) -> Option<usize> {
    let layout = std::alloc::Layout::from_size_align(bytes, align).ok()?;
    // SAFETY: a layout of non-zero size; never freed (as WebAssembly's
    // memory never shrinks).
    let p = unsafe { std::alloc::alloc_zeroed(layout) };
    (!p.is_null()).then_some(p as usize)
}
