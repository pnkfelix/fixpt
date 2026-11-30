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
//! count of), the description, the tags of its plan (the description
//! compiled, `Compiler`) and the plan's length in bytes, its bytes the plan; `buckets` a vector of chains; an entry a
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
const TAGS: usize = 5;
const PLAN_BYTES: usize = 6;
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
    let (plan, tags) = compile(heap, keys);
    let buckets = heap.make_vector(8, Value::FALSE);
    let tagv = heap.make_vector(tags.len(), Value::FALSE);
    for (i, tag) in tags.into_iter().enumerate() {
        heap.obj_set(tagv, i, tag);
    }
    let t = heap.make_bloblet(const { fixpt_heap::layout::kind("eqtable") }, 6, plan.len(), false);
    heap.set_bloblet_slot(t, PLAN_BYTES, Value::fixnum(plan.len() as i64));
    for (i, b) in plan.into_iter().enumerate() {
        heap.set_bloblet_byte(t, i, b).expect("a new bloblet's bytes are its maker's");
    }
    let stamp = if moves(heap, keys) { Value::fixnum(heap.collections() as i64) } else { Value::FALSE };
    heap.set_bloblet_slot(t, STAMP, stamp);
    heap.set_bloblet_slot(t, COUNT, Value::fixnum(0));
    heap.set_bloblet_slot(t, BUCKETS, buckets);
    heap.set_bloblet_slot(t, KEYS, keys);
    heap.set_bloblet_slot(t, TAGS, tagv);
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

/// A description compiled (`TODO.md` §324, step 4): what a table hashes and
/// compares its keys by, made once, when the table is, so that neither walks
/// the description's lists, looks up its names or allocates. A sequence of
/// `u32`s, each part at an offset: a code compared whole, `0` to `4`, alone;
/// a product `[5, n, f…]`, `f` its `n` fields' offsets; a sum `[6, n, (t,
/// a)…]`, `t` its arm's tag's index among the plan's tags and `a` the arm's
/// offset; a pair `[7, a, d]`, its `car`'s and `cdr`'s. A name, `(9 n d)`,
/// is the offset `d` is compiled at, and `(10 n)` within `d` that offset, so
/// a list of ints is `[7, 3, 0, 1]`: a pair whose `cdr` is itself. The tags
/// are symbols, which a collection may move: a table keeps them in a vector
/// it traces (field `TAGS`), its plan in its bytes.
struct Compiler<'h> {
    heap: &'h Heap,
    code: Vec<u32>,
    tags: Vec<Value>,
    names: Vec<(i64, u32)>,
}

impl Compiler<'_> {
    fn here(&self) -> u32 {
        u32::try_from(self.code.len()).expect("a key's description compiles to fewer than 2^32 words")
    }

    /// `d` compiled; its offset.
    fn part(&mut self, d: Value) -> u32 {
        let heap = self.heap;
        let at = self.here();
        if d.is_fixnum() {
            self.code.push(d.as_fixnum() as u32);
            return at;
        }
        let items = || {
            let mut l = heap.cdr(d);
            std::iter::from_fn(move || {
                l.is_pair().then(|| {
                    let x = heap.car(l);
                    l = heap.cdr(l);
                    x
                })
            })
        };
        match code(heap, d) {
            PRODUCT => {
                let fields: Vec<Value> = items().collect();
                self.code.extend([PRODUCT as u32, fields.len() as u32]);
                self.code.extend(std::iter::repeat_n(0, fields.len()));
                for (i, f) in fields.into_iter().enumerate() {
                    let off = self.part(f);
                    self.code[at as usize + 2 + i] = off;
                }
            }
            SUM => {
                let arms: Vec<Value> = items().collect();
                self.code.extend([SUM as u32, arms.len() as u32]);
                self.code.extend(std::iter::repeat_n(0, 2 * arms.len()));
                for (i, a) in arms.into_iter().enumerate() {
                    let t = self.tags.len() as u32;
                    self.tags.push(heap.car(a));
                    let off = self.part(nth(heap, a, 1));
                    self.code[at as usize + 2 + 2 * i] = t;
                    self.code[at as usize + 3 + 2 * i] = off;
                }
            }
            PAIR => {
                self.code.extend([PAIR as u32, 0, 0]);
                let a = self.part(nth(heap, d, 1));
                let b = self.part(nth(heap, d, 2));
                self.code[at as usize + 1] = a;
                self.code[at as usize + 2] = b;
            }
            NAMED => {
                // The body compiles at `at`, so a name within it is `at`;
                // a body that is itself a name compiles to nothing, and
                // names nothing within it.
                self.names.push((nth(heap, d, 1).as_fixnum(), at));
                let off = self.part(nth(heap, d, 2));
                self.names.pop();
                assert!((off as usize) < self.code.len(), "a named description is no bare name");
                return off;
            }
            NAME => {
                let n = nth(heap, d, 1).as_fixnum();
                return self.names.iter().rev().find(|(m, _)| *m == n).expect("a name is bound outside it").1;
            }
            c => unreachable!("no description has code {c}"),
        }
        at
    }
}

/// Description `d` compiled: its plan's bytes, its tags. The plan starts at
/// offset 0, or names it.
fn compile(heap: &Heap, d: Value) -> (Vec<u8>, Vec<Value>) {
    let mut c = Compiler { heap, code: vec![0], tags: Vec::new(), names: Vec::new() };
    let start = c.part(d);
    c.code[0] = start;
    (c.code.iter().flat_map(|w| w.to_le_bytes()).collect(), c.tags)
}

/// A compiled description, as read: its words, its tags.
struct Plan<'h> {
    code: &'h [u8],
    tags: Tags<'h>,
}

/// A plan's tags: a table's vector of them, or, for `same_key`, made for
/// the call, which collects nothing while they are held.
enum Tags<'h> {
    Table(Value),
    Made(&'h [Value]),
}

impl Plan<'_> {
    /// Table `t`'s plan, read with no look at its header.
    #[inline]
    fn of(heap: &Heap, t: Value) -> Plan<'_> {
        let len = heap.bloblet_slot(t, PLAN_BYTES).as_fixnum() as usize;
        Plan { code: heap.bloblet_suffix_prefix(t, len), tags: Tags::Table(heap.bloblet_slot(t, TAGS)) }
    }

    /// Tag `i`.
    fn tag(&self, heap: &Heap, i: u32) -> Value {
        match self.tags {
            Tags::Table(v) => heap.obj_ref(v, i as usize),
            Tags::Made(tags) => tags[i as usize],
        }
    }

    #[inline]
    fn at(&self, i: u32) -> u32 {
        let i = 4 * i as usize;
        u32::from_le_bytes(self.code[i..i + 4].try_into().expect("a plan's word is four bytes"))
    }

    fn start(&self) -> u32 {
        self.at(0)
    }

    /// The offset of sum `s`'s arm of `tag`.
    fn arm(&self, heap: &Heap, s: u32, tag: Value) -> u32 {
        for i in 0..self.at(s + 1) {
            if self.tag(heap, self.at(s + 2 + 2 * i)) == tag {
                return self.at(s + 3 + 2 * i);
            }
        }
        unreachable!("a sum's tag is its type's")
    }

    /// `v`'s hash as the part at `p` describes it, a part compared whole
    /// hashed here, with no call: a list's or product's items, mostly.
    #[inline(always)]
    fn part_hash(&self, heap: &Heap, p: u32, v: Value) -> u64 {
        match self.at(p) as i64 {
            c @ BY_IDENTITY..=BY_BYTEVECTOR => fold(0, whole_hash(heap, c, v)),
            _ => self.hash(heap, p, v),
        }
    }

    /// Whether `a` and `b` are one key as the part at `p` describes them,
    /// as `part_hash` hashes.
    #[inline(always)]
    fn part_same(&self, heap: &Heap, p: u32, a: Value, b: Value) -> bool {
        a == b
            || match self.at(p) as i64 {
                c @ BY_IDENTITY..=BY_BYTEVECTOR => same_whole(heap, c, a, b),
                _ => self.same(heap, p, a, b),
            }
    }

    /// `v`'s hash as the part at `p` describes it.
    fn hash(&self, heap: &Heap, p: u32, v: Value) -> u64 {
        let (mut p, mut v, mut h) = (p, v, 0u64);
        loop {
            match self.at(p) as i64 {
                c @ BY_IDENTITY..=BY_BYTEVECTOR => return fold(h, whole_hash(heap, c, v)),
                PRODUCT => {
                    // Each field but the last; the last in turn, as a loop.
                    let n = self.at(p + 1);
                    if n == 0 {
                        return h;
                    }
                    for i in 0..n - 1 {
                        h = fold(h, self.part_hash(heap, self.at(p + 2 + i), heap.bloblet_value(v, i as usize)));
                    }
                    (p, v) = (self.at(p + 1 + n), heap.bloblet_value(v, n as usize - 1));
                }
                SUM => {
                    let tag = heap.bloblet_value(v, 0);
                    h = fold(h, name_hash(heap, tag));
                    (p, v) = (self.arm(heap, p, tag), heap.bloblet_value(v, 1));
                }
                PAIR if v.is_pair() => {
                    h = fold(h, self.part_hash(heap, self.at(p + 1), heap.car(v)));
                    (p, v) = (self.at(p + 2), heap.cdr(v));
                }
                PAIR => return fold(h, v.raw()),
                c => unreachable!("no plan has code {c}"),
            }
        }
    }

    /// Whether `a` and `b` are one key as the part at `p` describes them.
    fn same(&self, heap: &Heap, p: u32, a: Value, b: Value) -> bool {
        let (mut p, mut a, mut b) = (p, a, b);
        loop {
            if a == b {
                return true;
            }
            match self.at(p) as i64 {
                c @ BY_IDENTITY..=BY_BYTEVECTOR => return same_whole(heap, c, a, b),
                PRODUCT => {
                    let n = self.at(p + 1);
                    if n == 0 {
                        return true;
                    }
                    for i in 0..n - 1 {
                        let i_ = i as usize;
                        if !self.part_same(heap, self.at(p + 2 + i), heap.bloblet_value(a, i_), heap.bloblet_value(b, i_)) {
                            return false;
                        }
                    }
                    let last = n as usize - 1;
                    (p, a, b) = (self.at(p + 1 + n), heap.bloblet_value(a, last), heap.bloblet_value(b, last));
                }
                SUM => {
                    let tag = heap.bloblet_value(a, 0);
                    if tag != heap.bloblet_value(b, 0) {
                        return false;
                    }
                    (p, a, b) = (self.arm(heap, p, tag), heap.bloblet_value(a, 1), heap.bloblet_value(b, 1));
                }
                PAIR if a.is_pair() && b.is_pair() => {
                    if !self.part_same(heap, self.at(p + 1), heap.car(a), heap.car(b)) {
                        return false;
                    }
                    (p, a, b) = (self.at(p + 2), heap.cdr(a), heap.cdr(b));
                }
                PAIR => return false,
                c => unreachable!("no plan has code {c}"),
            }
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

/// `v`'s hash, compared whole as code `c` says.
#[inline]
fn whole_hash(heap: &Heap, c: i64, v: Value) -> u64 {
    if c == BY_IDENTITY || (c == BY_VALUE && (v.is_fixnum() || v.is_immediate())) {
        return v.raw();
    }
    whole_hash_boxed(heap, c, v)
}

/// `whole_hash` of an object compared by value or contents.
fn whole_hash_boxed(heap: &Heap, c: i64, v: Value) -> u64 {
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
/// `eqv?`, which compares as a table of `keys` would, by the same plan.
pub fn same_key(heap: &Heap, keys: Value, a: Value, b: Value) -> bool {
    if keys.is_fixnum() {
        return a == b || same_whole(heap, keys.as_fixnum(), a, b);
    }
    let (code, tags) = compile(heap, keys);
    let plan = Plan { code: &code, tags: Tags::Made(&tags) };
    plan.same(heap, plan.start(), a, b)
}

/// `key`'s hash in `t`.
fn key_hash(heap: &Heap, t: Value, key: Value) -> u64 {
    let plan = Plan::of(heap, t);
    plan.hash(heap, plan.start(), key)
}

/// Which of `n` buckets hash `h` is in: `n` is a power of two, 8 doubled
/// (`make`, `clear`, `set`).
fn bucket_of(h: u64, n: usize) -> usize {
    debug_assert!(n.is_power_of_two());
    (h as usize) & (n - 1)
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
    let plan = Plan::of(heap, t);
    let h = kept(plan.hash(heap, plan.start(), key));
    let buckets = heap.bloblet_slot(t, BUCKETS);
    let mut before = None;
    let mut e = heap.obj_ref(buckets, bucket_of(h.as_fixnum() as u64, heap.obj_len(buckets)));
    while !e.is_false() {
        if heap.obj_ref(e, HASH) == h && plan.same(heap, plan.start(), heap.obj_ref(e, KEY), key) {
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

/// `key` given `value` in `t`; the buckets doubled past one entry each,
/// since each step along a chain is a cache miss where a table is large
/// (`TODO.md` §324, step 4).
pub fn set(heap: &mut Heap, t: Value, key: Value, value: Value) {
    let (found, _, h) = find(heap, t, key);
    if let Some(e) = found {
        heap.obj_set(e, VALUE, value);
        return;
    }
    let n = count(heap, t) + 1;
    heap.set_bloblet_slot(t, COUNT, Value::fixnum(n));
    let size = heap.obj_len(heap.bloblet_slot(t, BUCKETS));
    if n as usize > size {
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
