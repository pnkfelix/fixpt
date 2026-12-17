//! Files mapped and cut short, on WebAssembly (`docs/web.md`): no file is
//! mapped, so none is watched; the caller reads the file instead.

pub fn watch(_start: usize, _end: usize) -> bool {
    false
}

pub fn unwatch(_start: usize) {}
