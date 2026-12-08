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
//!   data form of its value with no header of its own. A value of no bytes
//!   (no value's data form is empty) marks its key removed: a layer of a
//!   store's (`mapstore.rs`) hides an older layer's entry so. The count in
//!   the header is of the entries not so marked.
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
//!
//! A mapped table holds its layers, newest first: one, a file's; or a
//! store's (`mapstore.rs`), each a file. A key's entry is the first a layer
//! has for it, newest first, none if that one marks it removed.

use crate::data::{self, Plan, PlanCache, Unwritable};
use std::rc::Rc;
use fixpt_heap::{layout, Heap, Value};

const MAGIC: &[u8; 3] = b"FXM";
const VERSION: u8 = 1;
const HEADER: usize = 32;
const KIND: u8 = layout::kind("mapped-table");
/// The table's values (`Heap::make_frozen`'s order): its description, its
/// count, a store's directory (a string; `#f` for a single file's), the
/// store's version (its manifest's next layer's number; 0 for a file's),
/// then its layers' bytevectors, newest first.
const DESC: usize = 0;
const COUNT: usize = 1;
const DIR: usize = 2;
const STORE_VERSION: usize = 3;
const LAYER0: usize = 4;
/// The header's fields' offsets.
const H_FINGERPRINT: usize = 4;
const H_COUNT: usize = 12;
const H_SLOTS: usize = 16;
const H_INDEX: usize = 20;
const H_ENTRIES: usize = 24;
const H_LENGTH: usize = 28;
/// A walk before its first entry, and past its last (`eqtable`'s). A place
/// between is a layer's number, from the newest, times 2^32, and the offset
/// of an entry in it.
pub const BEFORE: i64 = -1;
pub const AFTER: i64 = -2;
const MALFORMED: &str = "mmap-mapping-file: the file is malformed";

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
pub(crate) fn plan_of(plans: &mut PlanCache, heap: &Heap, desc: Value) -> Result<(Rc<Plan>, usize, usize), String> {
    let plan = plans.get(heap, desc)?;
    let (k, v) = plan.pair_parts().ok_or_else(|| format!("mapping->file: no keys' and values' description: {desc:?}"))?;
    Ok((plan, k, v))
}

/// Mapping `m`'s entries, as a walk gives them: a table's, or a file's.
pub(crate) fn entries_of(heap: &mut Heap, m: Value) -> Result<Vec<(Value, Value)>, String> {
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
    let entries: Vec<(&[u8], &[u8])> = encoded.iter().map(|(k, v)| (&k[..], &v[..])).collect();
    let mut out = head(plan.fingerprint(), &entries)?;
    write_entries(&mut out, &entries).expect("a vector takes every write");
    Ok(Ok(out))
}

/// A file's header and index, for `entries` (a key's bytes and its value's,
/// none if removed), in the order they are to follow.
pub(crate) fn head(fingerprint: u64, entries: &[(&[u8], &[u8])]) -> Result<Vec<u8>, String> {
    let slots = (2 * entries.len()).next_power_of_two().max(8);
    let entries_at = HEADER + 8 * slots;
    let mut index = vec![0u8; 8 * slots];
    let mut at = entries_at;
    for (key, value) in entries {
        let h = hash(key);
        let mut s = h as usize & (slots - 1);
        while u32_at(&index, 8 * s + 4) != Some(0) {
            s = (s + 1) & (slots - 1);
        }
        index[8 * s..8 * s + 4].copy_from_slice(&h.to_le_bytes());
        index[8 * s + 4..8 * s + 8].copy_from_slice(&small(at)?.to_le_bytes());
        small(key.len())?;
        small(value.len())?;
        at += 8 + key.len() + value.len();
    }
    let live = entries.iter().filter(|(_, v)| !v.is_empty()).count();
    let mut out = Vec::with_capacity(entries_at);
    out.extend_from_slice(MAGIC);
    out.push(VERSION);
    out.extend_from_slice(&fingerprint.to_le_bytes());
    for n in [live, slots, HEADER, entries_at, at] {
        out.extend_from_slice(&small(n)?.to_le_bytes());
    }
    out.extend_from_slice(&index);
    Ok(out)
}

/// `entries` written as a file's follow its index ([`head`]'s).
pub(crate) fn write_entries(w: &mut (impl std::io::Write + ?Sized), entries: &[(&[u8], &[u8])]) -> std::io::Result<()> {
    for (key, value) in entries {
        w.write_all(&(key.len() as u32).to_le_bytes())?;
        w.write_all(&(value.len() as u32).to_le_bytes())?;
        w.write_all(key)?;
        w.write_all(value)?;
    }
    Ok(())
}

/// `n` as a `u32`, the file's offsets' and lengths' width.
fn small(n: usize) -> Result<u32, String> {
    u32::try_from(n).map_err(|_| "mapping->file: the file would pass 4 GiB".to_string())
}

/// File bytes `b`'s header checked, as a mapping's of the shape whose
/// fingerprint is `fingerprint`: its count; or the offset of the first
/// field found wrong.
pub(crate) fn check_head(b: &[u8], fingerprint: u64) -> Result<usize, usize> {
    if b.len() < HEADER || &b[..3] != MAGIC || b[3] != VERSION {
        return Err(0);
    }
    if b[H_FINGERPRINT..H_COUNT] != fingerprint.to_le_bytes() {
        return Err(H_FINGERPRINT);
    }
    let field = |at| u32_at(b, at).expect("in the header");
    let (count, slots) = (field(H_COUNT), field(H_SLOTS));
    let checks = [
        (H_SLOTS, slots.is_power_of_two() && slots >= 8 && slots >= 2 * count),
        (H_INDEX, field(H_INDEX) == HEADER),
        (H_ENTRIES, field(H_ENTRIES) == HEADER + 8 * slots),
        (H_LENGTH, field(H_LENGTH) == b.len() && b.len() >= HEADER + 8 * slots),
    ];
    match checks.iter().find(|(_, ok)| !ok) {
        Some((at, _)) => Err(*at),
        None => Ok(count),
    }
}

/// File bytes `b` checked whole, as a mapping's of any shape: its header;
/// its entries, end to end; its index, each entry found by it where it is,
/// so that no key has two; and its count, the entries that are no removal.
/// Its fingerprint; or the offset of the first byte found wrong. What its
/// keys' and values' bytes hold is not read: a lookup finds that wrong.
pub(crate) fn check_whole(b: &[u8]) -> Result<u64, usize> {
    let fingerprint = match b.get(H_FINGERPRINT..H_COUNT) {
        Some(f) => u64::from_le_bytes(f.try_into().expect("eight bytes")),
        None => return Err(0),
    };
    let count = check_head(b, fingerprint)?;
    let offsets = entry_offsets(b).map_err(|_| H_ENTRIES)?;
    let slots = u32_at(b, H_SLOTS).expect("checked");
    if 2 * offsets.len() > slots {
        return Err(H_SLOTS);
    }
    let mut live = 0;
    for &at in &offsets {
        let (kl, vl) = entry_lengths(b, at).expect("checked");
        match find_in(b, &b[at + 8..at + 8 + kl]) {
            Ok(Some((v, _))) if v == at + 8 + kl => {}
            _ => return Err(at),
        }
        live += usize::from(vl > 0);
    }
    let used = (0..slots).filter(|s| u32_at(b, HEADER + 8 * s + 4) != Some(0)).count();
    if used != offsets.len() {
        return Err(HEADER);
    }
    if live != count {
        return Err(H_COUNT);
    }
    Ok(fingerprint)
}

/// The file whose bytes are bytevector `bv` as a mapping, its keys and
/// values as `desc` describes them: its header checked, nothing else read;
/// or the offset of the first byte of the header found wrong.
pub fn open(plans: &mut PlanCache, heap: &mut Heap, desc: Value, bv: Value) -> Result<Result<Value, usize>, String> {
    let (plan, _, _) = plan_of(plans, heap, desc)?;
    let b = heap.bytes_text(bv).expect("a bytevector");
    Ok(check_head(b, plan.fingerprint()).map(|count| table(heap, desc, count, None, &[bv])))
}

/// A mapped table of `layers`, newest first, each a file's bytes whose
/// header is checked, `count` the keys they have; a store's snapshot if
/// `store` is its directory (a string) and the version read.
pub(crate) fn table(heap: &mut Heap, desc: Value, count: usize, store: Option<(Value, u64)>, layers: &[Value]) -> Value {
    let (dir, version) = store.unwrap_or((Value::FALSE, 0));
    let mut fields = vec![desc, Value::fixnum(count as i64), dir, Value::fixnum(version as i64)];
    fields.extend_from_slice(layers);
    heap.make_frozen(KIND, &fields)
}

/// The store mapped table `t` is a snapshot of: its directory and the
/// version read; none for a single file's, or a mapping not mapped.
pub fn store_of(heap: &Heap, t: Value) -> Option<(String, u64)> {
    if !is_mapped(heap, t) {
        return None;
    }
    let dir = heap.bloblet_value(t, DIR);
    (dir != Value::FALSE).then(|| (heap.string_to_rust(dir), heap.bloblet_value(t, STORE_VERSION).as_fixnum() as u64))
}

/// How many entries mapped table `t` has.
pub fn count(heap: &Heap, t: Value) -> i64 {
    heap.bloblet_value(t, COUNT).as_fixnum()
}

fn layers(heap: &Heap, t: Value) -> usize {
    heap.bloblet_len(t) - LAYER0
}

fn layer(heap: &Heap, t: Value, i: usize) -> &[u8] {
    heap.bytes_text(heap.bloblet_value(t, LAYER0 + i)).expect("a bytevector")
}

/// Why a lookup failed: the file malformed at `at`.
fn malformed(at: usize) -> String {
    format!("mmap-mapping-file: the file is malformed at byte {at}")
}

/// Where the entry of the key whose bytes are `kb` is in file bytes `b`, if
/// it has one: the offset of its value's bytes, and their length (0 if it
/// marks the key removed).
pub(crate) fn find_in(b: &[u8], kb: &[u8]) -> Result<Option<(usize, usize)>, String> {
    let h = hash(kb);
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
        let (kl, vl) = entry_lengths(b, at).ok_or_else(|| malformed(at))?;
        if b[at + 8..at + 8 + kl] == kb[..] {
            return Ok(Some((at + 8 + kl, vl)));
        }
    }
    Ok(None)
}

/// The lengths of the key and the value of the entry at `at` in file bytes
/// `b`, checked to lie in it.
pub(crate) fn entry_lengths(b: &[u8], at: usize) -> Option<(usize, usize)> {
    let (kl, vl) = (u32_at(b, at)?, u32_at(b, at + 4)?);
    (at + 8).checked_add(kl)?.checked_add(vl).filter(|e| *e <= b.len()).map(|_| (kl, vl))
}

/// The entries of file bytes `b`, in order: each's offset.
pub(crate) fn entry_offsets(b: &[u8]) -> Result<Vec<usize>, String> {
    let mut at = u32_at(b, H_ENTRIES).ok_or_else(|| malformed(H_ENTRIES))?;
    let mut out = Vec::new();
    while at < b.len() {
        let (kl, vl) = entry_lengths(b, at).ok_or_else(|| malformed(at))?;
        out.push(at);
        at += 8 + kl + vl;
    }
    Ok(out)
}

/// Where the entry of the key whose bytes are `kb` is among `layers`,
/// newest first: the layer's number, the offset of its value's bytes and
/// their length; none if no layer has it or the first that has marks it
/// removed.
pub(crate) fn find_among<'a>(layers: impl IntoIterator<Item = &'a [u8]>, kb: &[u8]) -> Result<Option<(usize, usize, usize)>, String> {
    for (i, b) in layers.into_iter().enumerate() {
        match find_in(b, kb)? {
            Some((_, 0)) => return Ok(None),
            Some((at, len)) => return Ok(Some((i, at, len))),
            None => {}
        }
    }
    Ok(None)
}

/// Where `key`'s entry is in mapped table `t`, if it has one.
fn find(heap: &Heap, t: Value, plan: &Plan, kn: usize, key: Value) -> Result<Option<(usize, usize, usize)>, String> {
    let kb = match data::encode_part(heap, plan, kn, key, false)? {
        Ok(b) => b,
        // A key no file holds.
        Err(_) => return Ok(None),
    };
    find_among((0..layers(heap, t)).map(|i| layer(heap, t, i)), &kb)
}

/// The value of the bytes at `at` in layer `i`, `len` of them, as node `n`
/// describes it.
fn value_at(heap: &mut Heap, t: Value, i: usize, plan: &Plan, n: usize, at: usize, len: usize) -> Result<Value, String> {
    let bytes = layer(heap, t, i)[at..at + len].to_vec();
    data::decode_part(heap, plan, n, &bytes, 0).map_err(|k| malformed(at + k))
}

/// `key`'s value in mapped table `t`, if it has one.
pub fn lookup(plans: &mut PlanCache, heap: &mut Heap, t: Value, key: Value) -> Result<Option<Value>, String> {
    let (plan, kn, vn) = plan_of(plans, heap, heap.bloblet_value(t, DESC))?;
    match find(heap, t, &plan, kn, key)? {
        Some((i, at, len)) => value_at(heap, t, i, &plan, vn, at, len).map(Some),
        None => Ok(None),
    }
}

/// Whether mapped table `t` has `key`.
pub fn has(plans: &mut PlanCache, heap: &Heap, t: Value, key: Value) -> Result<bool, String> {
    let (plan, kn, _) = plan_of(plans, heap, heap.bloblet_value(t, DESC))?;
    Ok(find(heap, t, &plan, kn, key)?.is_some())
}

/// Whether the entry at `at` in layer `i` of `ls` is one a walk gives: not
/// a removal, its key in no newer layer.
pub(crate) fn live_in(ls: &[&[u8]], i: usize, at: usize) -> Result<bool, String> {
    let b = ls[i];
    let (kl, vl) = entry_lengths(b, at).ok_or_else(|| malformed(at))?;
    if vl == 0 {
        return Ok(false);
    }
    let kb = &b[at + 8..at + 8 + kl];
    for newer in &ls[..i] {
        if find_in(newer, kb)?.is_some() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The walk's next place in mapped table `t` after `at` (`BEFORE` for the
/// first), or `AFTER`: the layers newest first, each's entries in order,
/// each key once, none removed.
pub fn walk_next(heap: &Heap, t: Value, at: i64) -> Result<i64, &'static str> {
    if at == AFTER {
        return Ok(AFTER);
    }
    let ls: Vec<&[u8]> = (0..layers(heap, t)).map(|i| layer(heap, t, i)).collect();
    let start = |i: usize| -> Result<usize, &'static str> { u32_at(ls[i], H_ENTRIES).ok_or(MALFORMED) };
    let (mut i, mut next) = if at == BEFORE {
        if ls.is_empty() {
            return Ok(AFTER);
        }
        (0, start(0)?)
    } else {
        let (i, o) = ((at >> 32) as usize, (at & 0xffff_ffff) as usize);
        let (kl, vl) = ls.get(i).and_then(|b| entry_lengths(b, o)).ok_or(MALFORMED)?;
        (i, o + 8 + kl + vl)
    };
    loop {
        while next >= ls[i].len() {
            i += 1;
            if i == ls.len() {
                return Ok(AFTER);
            }
            next = start(i)?;
        }
        if live_in(&ls, i, next).map_err(|_| MALFORMED)? {
            return Ok(((i as i64) << 32) | next as i64);
        }
        let (kl, vl) = entry_lengths(ls[i], next).ok_or(MALFORMED)?;
        next += 8 + kl + vl;
    }
}

/// The key and value of the entry at `at` in mapped table `t`.
pub fn entry_at(heap: &mut Heap, t: Value, at: i64) -> Result<(Value, Value), &'static str> {
    // A walk's step compiles its own: walks are not lookups' hot paths.
    let (plan, kn, vn) = plan_of(&mut PlanCache::default(), heap, heap.bloblet_value(t, DESC)).map_err(|_| MALFORMED)?;
    if at < 0 {
        return Err(crate::eqtable::WALK_NOWHERE);
    }
    let (i, o) = ((at >> 32) as usize, (at & 0xffff_ffff) as usize);
    if i >= layers(heap, t) {
        return Err(crate::eqtable::WALK_NOWHERE);
    }
    let (kl, vl) = entry_lengths(layer(heap, t, i), o).ok_or(MALFORMED)?;
    let k = value_at(heap, t, i, &plan, kn, o + 8, kl).map_err(|_| MALFORMED)?;
    let v = value_at(heap, t, i, &plan, vn, o + 8 + kl, vl).map_err(|_| MALFORMED)?;
    Ok((k, v))
}
