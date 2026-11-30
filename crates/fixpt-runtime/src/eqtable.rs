//! Tables keyed by identity, by value or by structure (`eqtable`, PLAN.md
//! Q5; `TODO.md` §317), each table told how by its keys' description, a
//! constant the checker derived from their type (`(identity-of T)`).
//!
//! A description is a datum: a fixnum for a key compared whole, `0` by
//! identity (its address), `1` by value as `eqv?` compares (numbers of one
//! exactness by value, floats by their bits; characters, booleans; symbols
//! and keywords, interned, by identity, hashed by name), `2` a string, `3` a
//! `utf8` and `4` a bytevector by their contents; or a list, a frozen
//! compound compared part by part: `(5 d …)` a product, by its fields in
//! order; `(6 (tag d) …)` a sum, by its tag and then its value; `(7 a d)`
//! a pair (or `nil`), by its `car` and `cdr`; `(9 n d)` names `d` `n`, for
//! `(10 n)` within it to stand for, so a list's description is
//! `(9 0 (7 e (10 0)))`. Nothing frozen holds a cycle, so a walk ends.
//!
//! A collection moves objects, so a hash that holds an address (a
//! description with a `0` in it) goes stale at one. Such a table is stamped
//! with the heap's count of collections (minor and major) when its keys
//! were last hashed; an operation that finds the count moved rehashes every
//! entry first. That is Larceny's design (`src/Lib/Common/hashtable.sch`)
//! in its simplest form: one stamp, not a tablet for old keys and one for
//! young, which would rehash only the young after a minor collection. A
//! table whose hashes hold no address is never rehashed. Allocation never
//! collects outside a safepoint, so nothing moves during an operation.
//!
//! A table is a bloblet of kind `eqtable`, its fields the stamp (`#f` for a
//! table never rehashed), the count, the buckets (which it prints only the
//! count of) and the description; `buckets` a vector of chains; an entry a
//! vector `[key, value, next, hash]`, `next` another entry or `#f`. The type
//! is opaque to programs (`check::EQTABLE`), so nothing else sees this
//! layout.

use crate::num::N;
use fixpt_heap::{Heap, ObjType, Value};
use num_traits::ToPrimitive;

const STAMP: usize = 1;
const COUNT: usize = 2;
const BUCKETS: usize = 3;
const KEYS: usize = 4;
const KEY: usize = 0;
const VALUE: usize = 1;
const NEXT: usize = 2;
const HASH: usize = 3;

/// The descriptions' codes (the module's comment).
const BY_IDENTITY: i64 = 0;
const BY_VALUE: i64 = 1;
const BY_STRING: i64 = 2;
const BY_UTF8: i64 = 3;
const BY_BYTEVECTOR: i64 = 4;
const PRODUCT: i64 = 5;
const SUM: i64 = 6;
const PAIR: i64 = 7;
const NAMED: i64 = 9;
const NAME: i64 = 10;

/// A new table, with 8 buckets, its keys described by `keys`.
pub fn make(heap: &mut Heap, keys: Value) -> Value {
    let buckets = heap.make_vector(8, Value::FALSE);
    let t = heap.make_bloblet(const { fixpt_heap::layout::kind("eqtable") }, 4, 0, false);
    let stamp = if moves(heap, keys) { Value::fixnum(heap.collections() as i64) } else { Value::FALSE };
    heap.set_bloblet_slot(t, STAMP, stamp);
    heap.set_bloblet_slot(t, COUNT, Value::fixnum(0));
    heap.set_bloblet_slot(t, BUCKETS, buckets);
    heap.set_bloblet_slot(t, KEYS, keys);
    t
}

/// SplitMix64's finalizer: addresses differ mostly in their middle bits.
fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `h` with `x` folded in.
fn fold(h: u64, x: u64) -> u64 {
    mix(h.rotate_left(5) ^ x)
}

/// Item `i` of list `l`, read in place.
fn nth(heap: &Heap, mut l: Value, i: usize) -> Value {
    for _ in 0..i {
        l = heap.cdr(l);
    }
    heap.car(l)
}

/// Compound description `d`'s code, its first item.
fn code(heap: &Heap, d: Value) -> i64 {
    heap.car(d).as_fixnum()
}

/// Whether a key's hash under `d` may hold an address: a part compared by
/// identity.
fn moves(heap: &Heap, d: Value) -> bool {
    if d.is_fixnum() {
        return d.as_fixnum() == BY_IDENTITY;
    }
    let mut parts = heap.cdr(d);
    match code(heap, d) {
        PRODUCT | SUM | PAIR => {
            while parts.is_pair() {
                let p = heap.car(parts);
                // A sum's arm is `(tag d)`.
                let p = if p.is_pair() && !heap.car(p).is_fixnum() { nth(heap, p, 1) } else { p };
                if moves(heap, p) {
                    return true;
                }
                parts = heap.cdr(parts);
            }
            false
        }
        NAMED => moves(heap, nth(heap, d, 2)),
        _ => false,
    }
}

/// Description `d` with its names (`(9 n d)`) seen so far: a `(10 n)` the
/// description it names; a `(9 n d)`, `d`, named.
fn resolve(heap: &Heap, mut d: Value, names: &mut Vec<(i64, Value)>) -> Value {
    loop {
        if !d.is_pair() {
            return d;
        }
        match code(heap, d) {
            NAMED => {
                let body = nth(heap, d, 2);
                names.push((nth(heap, d, 1).as_fixnum(), body));
                d = body;
            }
            NAME => {
                let n = nth(heap, d, 1).as_fixnum();
                d = names.iter().rev().find(|(m, _)| *m == n).expect("a name is bound outside it").1;
            }
            _ => return d,
        }
    }
}

/// A number's hash, alike for equal numbers of one exactness.
fn number_hash(n: &N) -> Option<u64> {
    match n {
        N::Fix(i) => Some(*i as u64),
        N::Big(b) => Some(match b.to_i64() {
            Some(i) => i as u64,
            None => b.to_signed_bytes_le().iter().fold(0x9e37, |h, x| fold(h, u64::from(*x))),
        }),
        N::Flo(f) => Some(fold(0xf1, f.to_bits())),
        N::Rat(_) => None,
    }
}

/// A symbol's hash: the one it was made with, of its name (interned) or
/// prefix and seed (a gensym), its field 1, which no collection changes.
fn name_hash(heap: &Heap, sym: Value) -> u64 {
    heap.obj_ref(sym, 1).as_fixnum() as u64
}

/// `v`'s hash as `d` describes it.
fn hash(heap: &Heap, d: Value, v: Value, names: &mut Vec<(i64, Value)>) -> u64 {
    let (mut d, mut v, mut h) = (d, v, 0u64);
    loop {
        d = resolve(heap, d, names);
        if d.is_fixnum() {
            return fold(h, whole_hash(heap, d.as_fixnum(), v));
        }
        match code(heap, d) {
            PRODUCT => {
                // Each field but the last; the last in turn, as a loop.
                let mut parts = heap.cdr(d);
                if !parts.is_pair() {
                    return h;
                }
                let mut i = 0;
                while heap.cdr(parts).is_pair() {
                    h = fold(h, hash(heap, heap.car(parts), heap.bloblet_value(v, i), names));
                    parts = heap.cdr(parts);
                    i += 1;
                }
                (d, v) = (heap.car(parts), heap.bloblet_value(v, i));
            }
            SUM => {
                let tag = heap.bloblet_value(v, 0);
                h = fold(h, name_hash(heap, tag));
                (d, v) = (arm(heap, d, tag), heap.bloblet_value(v, 1));
            }
            PAIR if v.is_pair() => {
                h = fold(h, hash(heap, nth(heap, d, 1), heap.car(v), names));
                (d, v) = (nth(heap, d, 2), heap.cdr(v));
            }
            PAIR => return fold(h, v.raw()),
            c => unreachable!("no description has code {c}"),
        }
    }
}

/// The description of sum description `d`'s arm of `tag`.
fn arm(heap: &Heap, d: Value, tag: Value) -> Value {
    let mut arms = heap.cdr(d);
    while arms.is_pair() {
        let a = heap.car(arms);
        if heap.car(a) == tag {
            return nth(heap, a, 1);
        }
        arms = heap.cdr(arms);
    }
    unreachable!("a sum's tag is its type's")
}

/// `v`'s hash, compared whole as code `c` says.
fn whole_hash(heap: &Heap, c: i64, v: Value) -> u64 {
    match c {
        BY_IDENTITY => v.raw(),
        BY_VALUE if v.is_fixnum() || v.is_immediate() => v.raw(),
        BY_VALUE => match heap.obj_type(v) {
            Some(ObjType::Symbol) => name_hash(heap, v),
            _ if heap.is_keyword(v) => fold(1, name_hash(heap, heap.keyword_symbol(v))),
            _ => N::load(heap, v).and_then(|n| number_hash(&n)).unwrap_or(v.raw()),
        },
        BY_STRING => (0..heap.string_len(v)).fold(0x57, |h, i| fold(h, u64::from(heap.string_ref(v, i)))),
        BY_UTF8 => heap.utf8_text(v).iter().fold(0x58, |h, x| fold(h, u64::from(*x))),
        BY_BYTEVECTOR => (0..heap.bytevector_len(v)).fold(0x59, |h, i| fold(h, u64::from(heap.bytevector_ref(v, i)))),
        c => unreachable!("no description has code {c}"),
    }
}

/// Whether `a` and `b` are one key as `d` describes them.
fn same(heap: &Heap, d: Value, a: Value, b: Value, names: &mut Vec<(i64, Value)>) -> bool {
    let (mut d, mut a, mut b) = (d, a, b);
    loop {
        if a == b {
            return true;
        }
        d = resolve(heap, d, names);
        if d.is_fixnum() {
            return same_whole(heap, d.as_fixnum(), a, b);
        }
        match code(heap, d) {
            PRODUCT => {
                let mut parts = heap.cdr(d);
                if !parts.is_pair() {
                    return true;
                }
                let mut i = 0;
                while heap.cdr(parts).is_pair() {
                    if !same(heap, heap.car(parts), heap.bloblet_value(a, i), heap.bloblet_value(b, i), names) {
                        return false;
                    }
                    parts = heap.cdr(parts);
                    i += 1;
                }
                (d, a, b) = (heap.car(parts), heap.bloblet_value(a, i), heap.bloblet_value(b, i));
            }
            SUM => {
                let tag = heap.bloblet_value(a, 0);
                if tag != heap.bloblet_value(b, 0) {
                    return false;
                }
                (d, a, b) = (arm(heap, d, tag), heap.bloblet_value(a, 1), heap.bloblet_value(b, 1));
            }
            PAIR if a.is_pair() && b.is_pair() => {
                if !same(heap, nth(heap, d, 1), heap.car(a), heap.car(b), names) {
                    return false;
                }
                (d, a, b) = (nth(heap, d, 2), heap.cdr(a), heap.cdr(b));
            }
            PAIR => return false,
            c => unreachable!("no description has code {c}"),
        }
    }
}

/// Whether `a` and `b`, not identical, are one key compared whole as code
/// `c` says.
fn same_whole(heap: &Heap, c: i64, a: Value, b: Value) -> bool {
    match c {
        BY_IDENTITY => false,
        // Fixnums and the immediates are equal only identical; symbols and
        // keywords are interned, and so too.
        BY_VALUE if a.is_fixnum() || b.is_fixnum() || a.is_immediate() || b.is_immediate() => false,
        BY_VALUE => match (N::load(heap, a), N::load(heap, b)) {
            (Some(N::Flo(x)), Some(N::Flo(y))) => x.to_bits() == y.to_bits(),
            (Some(x), Some(y)) => x.is_exact() && y.is_exact() && x.num_eq(&y),
            _ => false,
        },
        BY_STRING => {
            let n = heap.string_len(a);
            n == heap.string_len(b) && (0..n).all(|i| heap.string_ref(a, i) == heap.string_ref(b, i))
        }
        BY_UTF8 => heap.utf8_text(a) == heap.utf8_text(b),
        BY_BYTEVECTOR => {
            let n = heap.bytevector_len(a);
            n == heap.bytevector_len(b) && (0..n).all(|i| heap.bytevector_ref(a, i) == heap.bytevector_ref(b, i))
        }
        c => unreachable!("no description has code {c}"),
    }
}

/// Whether `a` and `b` are one key as description `keys` says: FX-26's
/// `eqv?`, which compares as a table of `keys` would.
pub fn same_key(heap: &Heap, keys: Value, a: Value, b: Value) -> bool {
    same(heap, keys, a, b, &mut Vec::new())
}

/// `key`'s hash in `t`.
fn key_hash(heap: &Heap, t: Value, key: Value) -> u64 {
    hash(heap, heap.bloblet_slot(t, KEYS), key, &mut Vec::new())
}

/// Which of `n` buckets hash `h` is in.
fn bucket_of(h: u64, n: usize) -> usize {
    (h % n as u64) as usize
}

/// An entry's hash, as it is kept: a fixnum's width.
fn kept(h: u64) -> Value {
    Value::fixnum((h >> 4) as i64)
}

/// Every entry of `t` linked into `buckets`, by its hash; rehashed first,
/// if `rehash`, as the keys' addresses stand now.
fn relink(heap: &mut Heap, t: Value, buckets: Value, rehash: bool) {
    let old = heap.bloblet_slot(t, BUCKETS);
    let n = heap.obj_len(buckets);
    let mut entries = Vec::new();
    for i in 0..heap.obj_len(old) {
        let mut e = heap.obj_ref(old, i);
        while !e.is_false() {
            entries.push(e);
            e = heap.obj_ref(e, NEXT);
        }
        heap.obj_set(old, i, Value::FALSE);
    }
    for e in entries {
        if rehash {
            let h = kept(key_hash(heap, t, heap.obj_ref(e, KEY)));
            heap.obj_set(e, HASH, h);
        }
        let b = bucket_of(heap.obj_ref(e, HASH).as_fixnum() as u64, n);
        let first = heap.obj_ref(buckets, b);
        heap.obj_set(e, NEXT, first);
        heap.obj_set(buckets, b, e);
    }
    heap.set_bloblet_slot(t, BUCKETS, buckets);
    if !heap.bloblet_slot(t, STAMP).is_false() {
        heap.set_bloblet_slot(t, STAMP, Value::fixnum(heap.collections() as i64));
    }
}

/// `t`'s entries rehashed, if a collection may have moved what their
/// hashes hold.
fn fresh(heap: &mut Heap, t: Value) {
    let stamp = heap.bloblet_slot(t, STAMP);
    if !stamp.is_false() && stamp != Value::fixnum(heap.collections() as i64) {
        let buckets = heap.bloblet_slot(t, BUCKETS);
        relink(heap, t, buckets, true);
    }
}

/// The entry for `key` in `t`, the entry before it in its chain, and
/// `key`'s hash as kept.
fn find(heap: &mut Heap, t: Value, key: Value) -> (Option<Value>, Option<Value>, Value) {
    fresh(heap, t);
    let h = kept(key_hash(heap, t, key));
    let keys = heap.bloblet_slot(t, KEYS);
    let buckets = heap.bloblet_slot(t, BUCKETS);
    let mut before = None;
    let mut e = heap.obj_ref(buckets, bucket_of(h.as_fixnum() as u64, heap.obj_len(buckets)));
    while !e.is_false() {
        if heap.obj_ref(e, HASH) == h && same(heap, keys, heap.obj_ref(e, KEY), key, &mut Vec::new()) {
            return (Some(e), before, h);
        }
        before = Some(e);
        e = heap.obj_ref(e, NEXT);
    }
    (None, before, h)
}

/// `key`'s value in `t`, or `default`.
pub fn get(heap: &mut Heap, t: Value, key: Value, default: Value) -> Value {
    match find(heap, t, key).0 {
        Some(e) => heap.obj_ref(e, VALUE),
        None => default,
    }
}

/// The entry for `key` in `t`, or `#f`: what a `tagcase` on `mapping-lookup`
/// reads in place of the sum it would make (`TODO.md` §324), so that such a
/// lookup allocates nothing. Its value is read at once, before anything
/// else runs.
pub fn entry(heap: &mut Heap, t: Value, key: Value) -> Value {
    find(heap, t, key).0.unwrap_or(Value::FALSE)
}

/// Entry `e`'s value (`entry`).
pub fn entry_value(heap: &Heap, e: Value) -> Value {
    heap.obj_ref(e, VALUE)
}

/// `value` written to entry `e`, if it is still one of `t`'s (in the chain
/// its hash kept picks, compared by identity: no key hashed or compared),
/// else `key` given `value` as `set` gives it: `mapping-update!`'s write,
/// after its procedure, which may have deleted the key or emptied `t`
/// (`TODO.md` §324).
pub fn entry_set(heap: &mut Heap, t: Value, e: Value, key: Value, value: Value) {
    fresh(heap, t);
    if !e.is_false() {
        let buckets = heap.bloblet_slot(t, BUCKETS);
        let h = heap.obj_ref(e, HASH).as_fixnum() as u64;
        let mut x = heap.obj_ref(buckets, bucket_of(h, heap.obj_len(buckets)));
        while !x.is_false() {
            if x == e {
                heap.obj_set(e, VALUE, value);
                return;
            }
            x = heap.obj_ref(x, NEXT);
        }
    }
    set(heap, t, key, value);
}

/// `t` emptied: new buckets, as `make` gives, its stamp kept.
pub fn clear(heap: &mut Heap, t: Value) {
    let buckets = heap.make_vector(8, Value::FALSE);
    heap.set_bloblet_slot(t, BUCKETS, buckets);
    heap.set_bloblet_slot(t, COUNT, Value::fixnum(0));
}

pub fn has(heap: &mut Heap, t: Value, key: Value) -> bool {
    find(heap, t, key).0.is_some()
}

pub fn count(heap: &Heap, t: Value) -> i64 {
    heap.bloblet_slot(t, COUNT).as_fixnum()
}

/// `key` given `value` in `t`; the buckets doubled past two entries each.
pub fn set(heap: &mut Heap, t: Value, key: Value, value: Value) {
    let (found, _, h) = find(heap, t, key);
    if let Some(e) = found {
        heap.obj_set(e, VALUE, value);
        return;
    }
    let n = count(heap, t) + 1;
    heap.set_bloblet_slot(t, COUNT, Value::fixnum(n));
    let size = heap.obj_len(heap.bloblet_slot(t, BUCKETS));
    if n as usize > 2 * size {
        let bigger = heap.make_vector(2 * size, Value::FALSE);
        relink(heap, t, bigger, false);
    }
    let buckets = heap.bloblet_slot(t, BUCKETS);
    let b = bucket_of(h.as_fixnum() as u64, heap.obj_len(buckets));
    let e = heap.make_vector(4, Value::FALSE);
    heap.obj_set(e, KEY, key);
    heap.obj_set(e, VALUE, value);
    heap.obj_set(e, HASH, h);
    let first = heap.obj_ref(buckets, b);
    heap.obj_set(e, NEXT, first);
    heap.obj_set(buckets, b, e);
}

/// `key` taken out of `t`, if it is there.
pub fn delete(heap: &mut Heap, t: Value, key: Value) {
    let (Some(e), before, h) = find(heap, t, key) else { return };
    let next = heap.obj_ref(e, NEXT);
    match before {
        Some(b) => heap.obj_set(b, NEXT, next),
        None => {
            let buckets = heap.bloblet_slot(t, BUCKETS);
            let b = bucket_of(h.as_fixnum() as u64, heap.obj_len(buckets));
            heap.obj_set(buckets, b, next);
        }
    }
    let n = count(heap, t) - 1;
    heap.set_bloblet_slot(t, COUNT, Value::fixnum(n));
}
