//! A mapping whose table lives in a file (`TODO.md` §337, 5; the user's,
//! 2026-12-04: "this is what I want"): `(mapping->file K V m path)` writes
//! one, `(mmap-mapping-file K V path)` maps it and reads nothing more than
//! its header, a `(mapping K V const)` that a lookup reads in place: the key
//! written as data (`data.rs`), hashed, the index probed in the mapped
//! pages, and only the entry found decoded. Nothing writes it: its region
//! is `const`.
//!
//! The file (`docs/fx26.md`, "A mapping's file"), little-endian:
//!
//! - its header, 32 bytes: `FXM`, the version (1); the fingerprint of the
//!   shape of `(7 k v)`, the keys' and values' data descriptions as a pair
//!   (`data::Plan`); the count of entries, the index's slots (a power of
//!   two, at least 8, at least twice the count), where the index starts
//!   (32), where the entries start, and the file's length, each a `u32`;
//! - its index: each slot 8 bytes, the key's hash (the low 32 bits of the
//!   FNV-1a 64 of its bytes) and its entry's offset, `0` for none; a key
//!   in the first slot free from its hash's, onward and around, in the
//!   order the entries are written;
//! - its entries, in the order a walk of the mapping written gave them:
//!   the key's length and the value's (`u32`s), then their bytes, each the
//!   data form of its value with no header of its own.
//!
//! Keys are found by their bytes: data's bytes are canonical, so two keys
//! one entry (as a table of data keys compares them, every part by value)
//! have the same bytes and no others do. Files of at most 4 GiB (`u32`
//! offsets), as `mmap-file` maps.
//!
//! Opening checks the header and nothing after it, so that nothing else is
//! read. A lookup checks each offset and length against the file before it
//! reads there, and decodes as `bytes->data` does; a file found malformed
//! where a lookup reads (made by hand, or written in place while mapped)
//! fails the run, said, never undefined behavior.

use crate::data::{self, Plan, PlanCache, Unwritable};
use std::rc::Rc;
use fixpt_heap::{layout, Heap, Value};

const MAGIC: &[u8; 3] = b"FXM";
const VERSION: u8 = 1;
const HEADER: usize = 32;
const KIND: u8 = layout::kind("mapped-table");
/// The table's values (`Heap::make_frozen`'s order).
const BYTES: usize = 0;
const DESC: usize = 1;
const COUNT: usize = 2;
/// The header's fields' offsets.
const H_FINGERPRINT: usize = 4;
const H_COUNT: usize = 12;
const H_SLOTS: usize = 16;
const H_INDEX: usize = 20;
const H_ENTRIES: usize = 24;
const H_LENGTH: usize = 28;
/// A walk before its first entry, and past its last (`eqtable`'s).
pub const BEFORE: i64 = -1;
pub const AFTER: i64 = -2;

/// Whether `t` is a mapping read from a file.
pub fn is_mapped(heap: &Heap, t: Value) -> bool {
    t.is_bloblet() && heap.bloblet_kind(t) == KIND
}

fn u32_at(b: &[u8], at: usize) -> Option<usize> {
    b.get(at..at + 4).map(|w| u32::from_le_bytes(w.try_into().expect("four bytes")) as usize)
}

/// A key's hash, as the index keeps it.
fn hash(key: &[u8]) -> u32 {
    crate::prim::fingerprint(key.iter().copied()) as u32
}

/// Description `desc`, `(7 k v)`, compiled (kept in `plans`), and its
/// keys' and values' nodes.
fn plan_of(plans: &mut PlanCache, heap: &Heap, desc: Value) -> Result<(Rc<Plan>, usize, usize), String> {
    let plan = plans.get(heap, desc)?;
    let (k, v) = plan.pair_parts().ok_or_else(|| format!("mapping->file: no keys' and values' description: {desc:?}"))?;
    Ok((plan, k, v))
}

/// Mapping `m`'s entries, as a walk gives them: a table's, or a file's.
fn entries_of(heap: &mut Heap, m: Value) -> Result<Vec<(Value, Value)>, String> {
    let w = crate::eqtable::walk(heap, m);
    let mut out = Vec::new();
    while crate::eqtable::walk_next(heap, w)? {
        out.push(crate::eqtable::walk_entry(heap, w)?);
    }
    Ok(out)
}

/// Mapping `m`, its keys and values as `desc` describes them, as a file's
/// bytes; or why it has none (a key or value holding a cycle or a gensym).
/// `Err` for what the checkers rule out, or a file past 4 GiB.
pub fn write(plans: &mut PlanCache, heap: &mut Heap, desc: Value, m: Value) -> Result<Result<Vec<u8>, Unwritable>, String> {
    let (plan, kn, vn) = plan_of(plans, heap, desc)?;
    let mut encoded = Vec::new();
    for (k, v) in entries_of(heap, m)? {
        let key = match data::encode_part(heap, &plan, kn, k, false)? {
            Ok(b) => b,
            Err(why) => return Ok(Err(why)),
        };
        let value = match data::encode_part(heap, &plan, vn, v, false)? {
            Ok(b) => b,
            Err(why) => return Ok(Err(why)),
        };
        encoded.push((key, value));
    }
    let slots = (2 * encoded.len()).next_power_of_two().max(8);
    let entries_at = HEADER + 8 * slots;
    let mut index = vec![0u8; 8 * slots];
    let mut body = Vec::new();
    for (key, value) in &encoded {
        let at = entries_at + body.len();
        let h = hash(key);
        let mut s = h as usize & (slots - 1);
        while u32_at(&index, 8 * s + 4) != Some(0) {
            s = (s + 1) & (slots - 1);
        }
        index[8 * s..8 * s + 4].copy_from_slice(&h.to_le_bytes());
        index[8 * s + 4..8 * s + 8].copy_from_slice(&small(at)?.to_le_bytes());
        body.extend_from_slice(&small(key.len())?.to_le_bytes());
        body.extend_from_slice(&small(value.len())?.to_le_bytes());
        body.extend_from_slice(key);
        body.extend_from_slice(value);
    }
    let length = entries_at + body.len();
    let mut out = Vec::with_capacity(length);
    out.extend_from_slice(MAGIC);
    out.push(VERSION);
    out.extend_from_slice(&plan.fingerprint().to_le_bytes());
    for n in [encoded.len(), slots, HEADER, entries_at, length] {
        out.extend_from_slice(&small(n)?.to_le_bytes());
    }
    out.extend_from_slice(&index);
    out.extend_from_slice(&body);
    Ok(Ok(out))
}

/// `n` as a `u32`, the file's offsets' and lengths' width.
fn small(n: usize) -> Result<u32, String> {
    u32::try_from(n).map_err(|_| "mapping->file: the file would pass 4 GiB".to_string())
}

/// The file whose bytes are bytevector `bv` as a mapping, its keys and
/// values as `desc` describes them: its header checked, nothing else read;
/// or the offset of the first byte of the header found wrong.
pub fn open(plans: &mut PlanCache, heap: &mut Heap, desc: Value, bv: Value) -> Result<Result<Value, usize>, String> {
    let (plan, _, _) = plan_of(plans, heap, desc)?;
    let b = heap.bytes_text(bv).expect("a bytevector");
    if b.len() < HEADER || &b[..3] != MAGIC || b[3] != VERSION {
        return Ok(Err(0));
    }
    if b[H_FINGERPRINT..H_COUNT] != plan.fingerprint().to_le_bytes() {
        return Ok(Err(H_FINGERPRINT));
    }
    let field = |at| u32_at(b, at).expect("in the header");
    let (count, slots) = (field(H_COUNT), field(H_SLOTS));
    let checks = [
        (H_SLOTS, slots.is_power_of_two() && slots >= 8 && slots >= 2 * count),
        (H_INDEX, field(H_INDEX) == HEADER),
        (H_ENTRIES, field(H_ENTRIES) == HEADER + 8 * slots),
        (H_LENGTH, field(H_LENGTH) == b.len() && b.len() >= HEADER + 8 * slots),
    ];
    if let Some((at, _)) = checks.iter().find(|(_, ok)| !ok) {
        return Ok(Err(*at));
    }
    Ok(Ok(heap.make_frozen(KIND, &[bv, desc, Value::fixnum(count as i64)])))
}

/// How many entries mapped table `t` has.
pub fn count(heap: &Heap, t: Value) -> i64 {
    heap.bloblet_value(t, COUNT).as_fixnum()
}

/// Why a lookup failed: the file malformed at `at`.
fn malformed(at: usize) -> String {
    format!("mmap-mapping-file: the file is malformed at byte {at}")
}

/// Where `key`'s entry is in mapped table `t`'s file, if it has one: the
/// offset of its value's bytes, and their length.
fn find(heap: &Heap, t: Value, plan: &Plan, kn: usize, key: Value) -> Result<Option<(usize, usize)>, String> {
    let kb = match data::encode_part(heap, plan, kn, key, false)? {
        Ok(b) => b,
        // A key no file holds.
        Err(_) => return Ok(None),
    };
    let h = hash(&kb);
    let b = heap.bytes_text(heap.bloblet_value(t, BYTES)).expect("a bytevector");
    let slots = u32_at(b, H_SLOTS).ok_or_else(|| malformed(H_SLOTS))?;
    for i in 0..slots {
        let s = HEADER + 8 * ((h as usize + i) & (slots - 1));
        let (sh, at) = (u32_at(b, s).ok_or_else(|| malformed(s))?, u32_at(b, s + 4).ok_or_else(|| malformed(s))?);
        if at == 0 {
            return Ok(None);
        }
        if sh as u32 != h {
            continue;
        }
        let (kl, vl) = (u32_at(b, at).ok_or_else(|| malformed(at))?, u32_at(b, at + 4).ok_or_else(|| malformed(at))?);
        let end = (at + 8).checked_add(kl).and_then(|e| e.checked_add(vl)).filter(|e| *e <= b.len()).ok_or_else(|| malformed(at))?;
        if b[at + 8..at + 8 + kl] == kb[..] {
            return Ok(Some((at + 8 + kl, end - (at + 8 + kl))));
        }
    }
    Ok(None)
}

/// The value of the bytes at `at`, `len` of them, as node `n` describes it.
fn value_at(heap: &mut Heap, t: Value, plan: &Plan, n: usize, at: usize, len: usize) -> Result<Value, String> {
    let bytes = heap.bytes_text(heap.bloblet_value(t, BYTES)).expect("a bytevector")[at..at + len].to_vec();
    data::decode_part(heap, plan, n, &bytes, 0).map_err(|k| malformed(at + k))
}

/// `key`'s value in mapped table `t`, if it has one.
pub fn lookup(plans: &mut PlanCache, heap: &mut Heap, t: Value, key: Value) -> Result<Option<Value>, String> {
    let (plan, kn, vn) = plan_of(plans, heap, heap.bloblet_value(t, DESC))?;
    match find(heap, t, &plan, kn, key)? {
        Some((at, len)) => value_at(heap, t, &plan, vn, at, len).map(Some),
        None => Ok(None),
    }
}

/// Whether mapped table `t` has `key`.
pub fn has(plans: &mut PlanCache, heap: &Heap, t: Value, key: Value) -> Result<bool, String> {
    let (plan, kn, _) = plan_of(plans, heap, heap.bloblet_value(t, DESC))?;
    Ok(find(heap, t, &plan, kn, key)?.is_some())
}

/// The walk's next place in mapped table `t` after `at` (`BEFORE` for the
/// first), or `AFTER`.
pub fn walk_next(heap: &Heap, t: Value, at: i64) -> Result<i64, &'static str> {
    const MALFORMED: &str = "mmap-mapping-file: the file is malformed";
    let b = heap.bytes_text(heap.bloblet_value(t, BYTES)).expect("a bytevector");
    let next = if at == BEFORE {
        u32_at(b, H_ENTRIES).ok_or(MALFORMED)?
    } else if at == AFTER {
        return Ok(AFTER);
    } else {
        let at = at as usize;
        let (kl, vl) = (u32_at(b, at).ok_or(MALFORMED)?, u32_at(b, at + 4).ok_or(MALFORMED)?);
        at + 8 + kl + vl
    };
    Ok(if next >= b.len() { AFTER } else { next as i64 })
}

/// The key and value of the entry at `at` in mapped table `t`.
pub fn entry_at(heap: &mut Heap, t: Value, at: i64) -> Result<(Value, Value), &'static str> {
    const MALFORMED: &str = "mmap-mapping-file: the file is malformed";
    // A walk's step compiles its own: walks are not lookups' hot paths.
    let (plan, kn, vn) = plan_of(&mut PlanCache::default(), heap, heap.bloblet_value(t, DESC)).map_err(|_| MALFORMED)?;
    let at = usize::try_from(at).map_err(|_| crate::eqtable::WALK_NOWHERE)?;
    let b = heap.bytes_text(heap.bloblet_value(t, BYTES)).expect("a bytevector");
    let (kl, vl) = (u32_at(b, at).ok_or(MALFORMED)?, u32_at(b, at + 4).ok_or(MALFORMED)?);
    if (at + 8).checked_add(kl).and_then(|e| e.checked_add(vl)).is_none_or(|e| e > b.len()) {
        return Err(MALFORMED);
    }
    let k = value_at(heap, t, &plan, kn, at + 8, kl).map_err(|_| MALFORMED)?;
    let v = value_at(heap, t, &plan, vn, at + 8 + kl, vl).map_err(|_| MALFORMED)?;
    Ok((k, v))
}
