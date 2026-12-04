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
//! description with a `0` in it) goes stale at one, and so does one in a
//! heap made of an image or with one spliced in. Such a table is stamped
//! with the heap's count of moves (`Heap::move_count`: its collections, minor
//! and major, and past each image's count) when its keys were last hashed;
//! an operation that finds the count moved rehashes every entry first, and
//! indexes them anew, lazily, so no collection does more.
//! That is Larceny's design (`src/Lib/Common/hashtable.sch`) in its
//! simplest form: one stamp, not a tablet for old keys and one for young,
//! which would rehash only the young after a minor collection. A table whose
//! hashes hold no address is never rehashed. Allocation never collects
//! outside a safepoint, so nothing moves during an operation.
//!
//! The layout (`TODO.md` §324, step 5) is CPython's since 3.6: the entries
//! dense, in a vector, in the order they were added, each three words, its
//! key, value and kept hash (`#f` for a hole); and an index, a raw object
//! the collector does not trace, of 64-bit slots, open addressing with
//! linear probing, each empty or an entry's number plus one and its kept
//! hash (`make_index`), twice as many as the entries' places. A walk goes
//! through the entries in their order: a function of the operations made
//! on the table alone, never of addresses or collections. A mapping's
//! delete moves its last entry into the place emptied; an ordered
//! mapping's (`ORDERED`) leaves a hole, and drops its holes, the order
//! kept, once they are half its entries.
//!
//! A table is a bloblet of kind `eqtable`, its fields below, its bytes its
//! plan (the description compiled, `Compiler`). The type is opaque to
//! programs (`check::MAPPING`), so nothing else sees this layout.

use crate::num::N;
use fixpt_heap::{Heap, ObjType, Value};
use num_traits::ToPrimitive;

/// The heap's count of moves when the hashes were made, or `#f` for
/// a table whose hashes hold no address.
const STAMP: usize = 1;
/// How many keys it has.
const COUNT: usize = 2;
/// The entries' vector.
const ENTRIES: usize = 3;
/// The keys' description, and its plan's tags and length in bytes.
const KEYS: usize = 4;
const TAGS: usize = 5;
const PLAN_BYTES: usize = 6;
/// The index.
const INDEX: usize = 7;
/// How many entries' places are taken, holes among them.
const USED: usize = 8;
/// The count of changes to which entries are where (`bump`), which a walk
/// reads.
const VERSION: usize = 9;
/// `#t` for an ordered mapping.
const ORDERED: usize = 10;
/// The key `entry` found last, its entry's place, and the version then.
const LAST_KEY: usize = 11;
const LAST_ENTRY: usize = 12;
const LAST_VERSION: usize = 13;
const FIELDS: usize = 13;
/// An entry's words.
const KEY: usize = 0;
const VALUE: usize = 1;
const HASH: usize = 2;
const ENTRY_WORDS: usize = 3;
/// A new table's room.
const FIRST_CAPACITY: usize = 4;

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

/// A new table, empty, its keys described by `keys`; an ordered mapping
/// if `ordered`.
pub fn make(heap: &mut Heap, keys: Value, ordered: bool) -> Value {
    // A witness made a plan by the compilers (`plan_of`): its description.
    let keys = description(heap, keys);
    let (plan, tags) = compile(heap, keys);
    let tagv = heap.make_vector(tags.len(), Value::FALSE);
    for (i, tag) in tags.into_iter().enumerate() {
        heap.obj_set(tagv, i, tag);
    }
    let t = heap.make_bloblet(const { fixpt_heap::layout::kind("eqtable") }, FIELDS, plan.len(), false);
    heap.set_bloblet_slot(t, PLAN_BYTES, Value::fixnum((plan.len()) as i64));
    for (i, b) in plan.into_iter().enumerate() {
        heap.set_bloblet_byte(t, i, b).expect("a new bloblet's bytes are its maker's");
    }
    let stamp = if moves(heap, keys) { Value::fixnum(heap.move_count() as i64) } else { Value::FALSE };
    heap.set_bloblet_slot(t, STAMP, stamp);
    heap.set_bloblet_slot(t, KEYS, keys);
    heap.set_bloblet_slot(t, TAGS, tagv);
    heap.set_bloblet_slot(t, ORDERED, Value::boolean(ordered));
    heap.set_bloblet_slot(t, VERSION, Value::fixnum((0) as i64));
    heap.set_bloblet_slot(t, LAST_ENTRY, Value::fixnum((0) as i64));
    heap.set_bloblet_slot(t, LAST_VERSION, Value::FALSE);
    clear(heap, t);
    t
}

/// The hash (`TODO.md` §325, the user's: one cheaper for a compiler to
/// make in line, "a pair of u32's"): a key is a stream of words, each
/// folded into a `u32` as FNV-1a folds, its low half and then its high;
/// a string's characters one at a time. MurmurHash3's finalizer mixes the
/// key's hash once, at its end, so that its low bits, an index's slot,
/// depend on every bit. Every constant fits a fixnum and every value a
/// `u32`, so FX-26 code could make the same hash with no bignum. Fixed,
/// so that a file may keep it (`TODO.md` §337, 4): specified in `fx26.md`
/// ("The hash of a key"), held to by `tests/table_hash.rs`.
const BASIS: u32 = 2_166_136_261;
const PRIME: u32 = 16_777_619;
/// The word a list's end is, and what a keyword's symbol is set apart by.
const END: u64 = 0x6e69_6c00;
const KEYWORD: u64 = 0x6b77_0000;

/// `h` with one `u32` folded in.
#[inline(always)]
fn fold32(h: u32, x: u32) -> u32 {
    (h ^ x).wrapping_mul(PRIME)
}

/// `h` with word `x` folded in: its low half, then its high.
#[inline(always)]
fn fold(h: u32, x: u64) -> u32 {
    fold32(fold32(h, x as u32), (x >> 32) as u32)
}

/// MurmurHash3's `fmix32`.
fn finish(mut h: u32) -> u32 {
    h ^= h >> 16;
    h = h.wrapping_mul(0x85eb_ca6b);
    h ^= h >> 13;
    h = h.wrapping_mul(0xc2b2_ae35);
    h ^ (h >> 16)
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

/// Bytevector `bv`'s bytes, lent in place with no look at its header, as a
/// table's plan is (`Heap::bloblet_suffix_prefix`): it has no fields, so
/// its suffix is its length word and then its bytes.
fn bytevector_bytes(heap: &Heap, bv: Value) -> &[u8] {
    let len = u64::from_le_bytes(heap.bloblet_suffix_prefix(bv, 8).try_into().expect("a word")) as usize;
    debug_assert_eq!(len, heap.bytevector_len(bv));
    &heap.bloblet_suffix_prefix(bv, 8 + len)[8..]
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

    /// `h` with `v` folded in as the part at `p` describes it, a part
    /// compared whole folded here, with no call: a list's or product's
    /// items, mostly.
    #[inline(always)]
    fn part_hash(&self, heap: &Heap, p: u32, v: Value, h: u32) -> u32 {
        match self.at(p) as i64 {
            c @ BY_IDENTITY..=BY_BYTEVECTOR => whole_hash(heap, c, v, h),
            _ => self.hash(heap, p, v, h),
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

    /// The plan's shape, where it is one of the common two (`Shape`).
    #[inline]
    fn shape(&self) -> Shape {
        let s = self.start();
        let by_value = |p: u32| self.at(p) as i64 == BY_VALUE;
        match self.at(s) as i64 {
            PAIR if by_value(self.at(s + 1)) && self.at(s + 2) == s => Shape::Values,
            PRODUCT if (0..self.at(s + 1)).all(|i| by_value(self.at(s + 2 + i))) => Shape::Fields(self.at(s + 1) as usize),
            _ => Shape::Any,
        }
    }

    /// `key`'s hash, finished: by its shape's loop where it has one, the
    /// same hash `hash` makes.
    #[inline]
    fn key_hash(&self, heap: &Heap, shape: Shape, key: Value) -> u32 {
        finish(match shape {
            Shape::Values => {
                let (mut v, mut h) = (key, BASIS);
                while v.is_pair() {
                    h = whole_hash(heap, BY_VALUE, heap.car(v), h);
                    v = heap.cdr(v);
                }
                fold(h, END)
            }
            Shape::Fields(n) => (0..n).fold(BASIS, |h, i| whole_hash(heap, BY_VALUE, heap.bloblet_value(key, i), h)),
            Shape::Any => self.hash(heap, self.start(), key, BASIS),
        })
    }

    /// Whether `a` and `b` are one key, by their shape's loop where it has
    /// one, as `same` says.
    #[inline]
    fn same_key(&self, heap: &Heap, shape: Shape, a: Value, b: Value) -> bool {
        let one = |x: Value, y: Value| x == y || same_whole(heap, BY_VALUE, x, y);
        match shape {
            Shape::Values => {
                let (mut a, mut b) = (a, b);
                loop {
                    if a == b {
                        return true;
                    }
                    if !(a.is_pair() && b.is_pair() && one(heap.car(a), heap.car(b))) {
                        return false;
                    }
                    (a, b) = (heap.cdr(a), heap.cdr(b));
                }
            }
            Shape::Fields(n) => a == b || (0..n).all(|i| one(heap.bloblet_value(a, i), heap.bloblet_value(b, i))),
            Shape::Any => self.same(heap, self.start(), a, b),
        }
    }

    /// `h` with `v` folded in as the part at `p` describes it: its words in
    /// order, a compound's parts each in turn, nothing else between them.
    fn hash(&self, heap: &Heap, p: u32, v: Value, h: u32) -> u32 {
        let (mut p, mut v, mut h) = (p, v, h);
        loop {
            match self.at(p) as i64 {
                c @ BY_IDENTITY..=BY_BYTEVECTOR => return whole_hash(heap, c, v, h),
                PRODUCT => {
                    // Each field but the last; the last in turn, as a loop.
                    let n = self.at(p + 1);
                    if n == 0 {
                        return h;
                    }
                    for i in 0..n - 1 {
                        h = self.part_hash(heap, self.at(p + 2 + i), heap.bloblet_value(v, i as usize), h);
                    }
                    (p, v) = (self.at(p + 1 + n), heap.bloblet_value(v, n as usize - 1));
                }
                SUM => {
                    let tag = heap.bloblet_value(v, 0);
                    h = fold(h, name_hash(heap, tag));
                    (p, v) = (self.arm(heap, p, tag), heap.bloblet_value(v, 1));
                }
                PAIR if v.is_pair() => {
                    h = self.part_hash(heap, self.at(p + 1), heap.car(v), h);
                    (p, v) = (self.at(p + 2), heap.cdr(v));
                }
                // A list's end: `nil`, the one thing not a pair.
                PAIR => return fold(h, END),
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

/// The two shapes of key most tables have, hashed and compared by loops of
/// their own, with no look at the plan for each part (`TODO.md` §325): a
/// list of values compared whole by value (`(listof int acyclic)`), a
/// product of them.
#[derive(Clone, Copy)]
enum Shape {
    Values,
    Fields(usize),
    Any,
}

/// `h` with a number folded in, alike for equal numbers of one exactness:
/// an integer in an `i64` as its word (a fixnum's value, so FX-26 folds a
/// fixnum with no look at its representation), a larger one by its bytes,
/// a float by its bits after a word of its own; a ratio is `None`.
fn number_hash(n: &N, h: u32) -> Option<u32> {
    match n {
        N::Fix(i) => Some(fold(h, *i as u64)),
        N::Big(b) => Some(match b.to_i64() {
            Some(i) => fold(h, i as u64),
            None => b.to_signed_bytes_le().iter().fold(fold(h, 0x9e37), |h, x| fold32(h, u32::from(*x))),
        }),
        N::Flo(f) => Some(fold(fold(h, 0xf1), f.to_bits())),
        N::Rat(_) => None,
    }
}

/// A symbol's hash: the one it was made with, of its name (interned) or
/// prefix and seed (a gensym), its field 1, which no collection changes.
fn name_hash(heap: &Heap, sym: Value) -> u64 {
    heap.obj_ref(sym, 1).as_fixnum() as u64
}

/// `h` with `v` folded in, compared whole as code `c` says: a fixnum its
/// value, another immediate or an object by identity its bits.
#[inline]
fn whole_hash(heap: &Heap, c: i64, v: Value, h: u32) -> u32 {
    if c == BY_VALUE && v.is_fixnum() {
        return fold(h, v.as_fixnum() as u64);
    }
    if c == BY_IDENTITY || (c == BY_VALUE && v.is_immediate()) {
        return fold(h, v.raw());
    }
    whole_hash_boxed(heap, c, v, h)
}

/// `whole_hash` of an object compared by value or contents.
fn whole_hash_boxed(heap: &Heap, c: i64, v: Value, h: u32) -> u32 {
    match c {
        BY_IDENTITY => fold(h, v.raw()),
        BY_VALUE if v.is_fixnum() => fold(h, v.as_fixnum() as u64),
        BY_VALUE if v.is_immediate() => fold(h, v.raw()),
        BY_VALUE => match heap.obj_type(v) {
            Some(ObjType::Symbol) => fold(h, name_hash(heap, v)),
            _ if heap.is_keyword(v) => fold(fold(h, KEYWORD), name_hash(heap, heap.keyword_symbol(v))),
            _ => N::load(heap, v).and_then(|n| number_hash(&n, h)).unwrap_or_else(|| fold(h, v.raw())),
        },
        BY_STRING => (0..heap.string_len(v)).fold(h, |h, i| fold32(h, heap.string_ref(v, i) as u32)),
        BY_UTF8 => heap.utf8_text(v).iter().fold(h, |h, x| fold32(h, u32::from(*x))),
        BY_BYTEVECTOR => (0..heap.bytevector_len(v)).fold(h, |h, i| fold32(h, u32::from(heap.bytevector_ref(v, i)))),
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
        // A word at a time, as `string=?` and `equal?` compare them.
        BY_STRING => heap.string_cmp(a, b).is_eq(),
        BY_UTF8 => heap.utf8_text(a) == heap.utf8_text(b),
        BY_BYTEVECTOR => bytevector_bytes(heap, a) == bytevector_bytes(heap, b),
        c => unreachable!("no description has code {c}"),
    }
}

/// Description `keys` compiled once, as a datum (`TODO.md` §325): `(BYTES
/// TAGS DESCRIPTION)`, the plan's words a bytevector, its sums' tags a
/// vector, and the description it was made of, which a table keeps. A
/// description is a fixnum or a list whose first item is a fixnum, so no
/// plan is one. Made by the compilers of `eqv?`'s witness, which no program
/// sees (`%keys-plan`; not `identity-of`'s, a value a program may show), so
/// that it is made as the code is and kept as any constant is, in a
/// `.fasl`, and in a body inlined; `same_key` reads it in place. A table
/// given one compiles its description, once. A
/// description compared whole is its own plan; anything not a description
/// (the name is a standard one, which a program may call) is given back
/// as it is.
pub fn plan_of(heap: &mut Heap, keys: Value) -> Value {
    if keys.is_fixnum() || is_plan(heap, keys) || !well_formed(heap, keys, &mut Vec::new()) {
        return keys;
    }
    let (plan, tags) = compile(heap, keys);
    let bytes = heap.make_bytevector(&plan);
    let tagv = heap.make_vector(tags.len(), Value::FALSE);
    for (i, tag) in tags.into_iter().enumerate() {
        heap.obj_set(tagv, i, tag);
    }
    // Allocation never collects, so none of these moves meanwhile.
    let l = heap.cons(keys, Value::NULL);
    let l = heap.cons(tagv, l);
    heap.cons(bytes, l)
}

/// Whether `v` is a plan datum (`plan_of`).
fn is_plan(heap: &Heap, v: Value) -> bool {
    v.is_pair() && heap.obj_type(heap.car(v)) == Some(ObjType::Bytevector)
}

/// Whether `d` is a description `Compiler` compiles: what the checker
/// writes (`keys.rs`); `names` the names bound around it.
fn well_formed(heap: &Heap, d: Value, names: &mut Vec<i64>) -> bool {
    if d.is_fixnum() {
        return (BY_IDENTITY..=BY_BYTEVECTOR).contains(&d.as_fixnum());
    }
    if !d.is_pair() || !heap.car(d).is_fixnum() {
        return false;
    }
    let mut items = Vec::new();
    let mut l = heap.cdr(d);
    while l.is_pair() {
        items.push(heap.car(l));
        l = heap.cdr(l);
    }
    if l != Value::NULL {
        return false;
    }
    match heap.car(d).as_fixnum() {
        PRODUCT => items.iter().all(|&f| well_formed(heap, f, names)),
        // An arm, `(tag d)`.
        SUM => items.iter().all(|&a| {
            a.is_pair()
                && heap.cdr(a).is_pair()
                && heap.cdr(heap.cdr(a)) == Value::NULL
                && well_formed(heap, heap.car(heap.cdr(a)), names)
        }),
        PAIR => items.len() == 2 && items.iter().all(|&p| well_formed(heap, p, names)),
        NAMED if items.len() == 2 && items[0].is_fixnum() => {
            // Its body no bare name, as `Compiler` asks.
            let body = items[1];
            if body.is_pair() && heap.car(body) == Value::fixnum(NAME) {
                return false;
            }
            names.push(items[0].as_fixnum());
            let ok = well_formed(heap, body, names);
            names.pop();
            ok
        }
        NAME => items.len() == 1 && items[0].is_fixnum() && names.contains(&items[0].as_fixnum()),
        _ => false,
    }
}

/// The description `keys` is, or a plan was made of (`plan_of`).
fn description(heap: &Heap, keys: Value) -> Value {
    if is_plan(heap, keys) { heap.car(heap.cdr(heap.cdr(keys))) } else { keys }
}

/// Whether `a` and `b` are one key as description `keys` says, or its plan
/// (`plan_of`): FX-26's `eqv?`, which compares as a table of `keys` would,
/// by the same plan. A description not made a plan is compiled for the
/// call (the evaluator's, which makes none).
pub fn same_key(heap: &Heap, keys: Value, a: Value, b: Value) -> bool {
    if keys.is_fixnum() {
        return a == b || same_whole(heap, keys.as_fixnum(), a, b);
    }
    if is_plan(heap, keys) {
        let rest = heap.cdr(keys);
        let plan = Plan { code: bytevector_bytes(heap, heap.car(keys)), tags: Tags::Table(heap.car(rest)) };
        let shape = plan.shape();
        return plan.same_key(heap, shape, a, b);
    }
    let (code, tags) = compile(heap, keys);
    let plan = Plan { code: &code, tags: Tags::Made(&tags) };
    plan.same(heap, plan.start(), a, b)
}

/// `key`'s hash in `t`.
pub fn key_hash(heap: &Heap, t: Value, key: Value) -> u32 {
    let plan = Plan::of(heap, t);
    finish(plan.hash(heap, plan.start(), key, BASIS))
}

/// An entry's hash, as it is kept.
fn kept(h: u32) -> Value {
    Value::fixnum(i64::from(h))
}

/// A kept hash's first slot among an index's `n`, a power of two.
fn home(h: Value, n: usize) -> usize {
    debug_assert!(n.is_power_of_two());
    (h.as_fixnum() as usize) & (n - 1)
}

/// How many entries `t` has room for, its index twice as many slots.
fn capacity(heap: &Heap, t: Value) -> usize {
    heap.obj_len(heap.bloblet_slot(t, ENTRIES)) / ENTRY_WORDS
}

/// The index: a raw object of `n` slots, a word each after its length
/// word, each `0` (empty) or an entry's: its number plus one in the low
/// half, its kept hash in the high (`TODO.md` §325), so that a probe passes
/// a slot of another hash without reading its entry, which is elsewhere in
/// memory where the slot's neighbours are in its cache line.
fn make_index(heap: &mut Heap, n: usize) -> Value {
    let idx = heap.alloc(ObjType::Bytevector, 1 + n, Value::fixnum(0));
    heap.set_raw_word(idx, 0, (8 * n) as u64);
    for w in 1..1 + n {
        heap.set_raw_word(idx, w, 0);
    }
    idx
}

fn slots(heap: &Heap, idx: Value) -> usize {
    heap.raw_word(idx, 0) as usize / 8
}

#[inline]
fn slot(heap: &Heap, idx: Value, s: usize) -> u64 {
    heap.raw_word(idx, 1 + s)
}

fn set_slot(heap: &mut Heap, idx: Value, s: usize, x: u64) {
    heap.set_raw_word(idx, 1 + s, x);
}

/// The slot naming entry `i`, of kept hash `h`.
fn slot_word(h: Value, i: usize) -> u64 {
    ((h.as_fixnum() as u64) << 32) | (i as u64 + 1)
}

/// The entry a full slot names.
#[inline]
fn slot_entry(x: u64) -> usize {
    (x & 0xffff_ffff) as usize - 1
}

/// The kept hash a full slot holds.
#[inline]
fn slot_hash(x: u64) -> Value {
    Value::fixnum((x >> 32) as i64)
}

/// Entry `i`'s key, value and kept hash (`#f` for a hole).
fn entry_key(heap: &Heap, es: Value, i: usize) -> Value {
    heap.obj_ref(es, ENTRY_WORDS * i + KEY)
}
fn entry_val(heap: &Heap, es: Value, i: usize) -> Value {
    heap.obj_ref(es, ENTRY_WORDS * i + VALUE)
}
fn entry_hash(heap: &Heap, es: Value, i: usize) -> Value {
    heap.obj_ref(es, ENTRY_WORDS * i + HASH)
}

fn put_entry(heap: &mut Heap, es: Value, i: usize, key: Value, value: Value, h: Value) {
    heap.obj_set(es, ENTRY_WORDS * i + KEY, key);
    heap.obj_set(es, ENTRY_WORDS * i + VALUE, value);
    heap.obj_set(es, ENTRY_WORDS * i + HASH, h);
}

/// The slot of index `idx` that names entry `i`, of kept hash `h`.
fn slot_of(heap: &Heap, idx: Value, h: Value, i: usize) -> usize {
    let n = slots(heap, idx);
    let mut s = home(h, n);
    while slot(heap, idx, s) != slot_word(h, i) {
        debug_assert!(slot(heap, idx, s) != 0, "an entry is in its index");
        s = (s + 1) & (n - 1);
    }
    s
}

/// Entry `i`, of kept hash `h`, named in index `idx`, at the first empty
/// slot from its home: no entry already there is equal to it.
fn index_entry(heap: &mut Heap, idx: Value, h: Value, i: usize) {
    let n = slots(heap, idx);
    let mut s = home(h, n);
    while slot(heap, idx, s) != 0 {
        s = (s + 1) & (n - 1);
    }
    set_slot(heap, idx, s, slot_word(h, i));
}

/// Slot `s` of index `idx` emptied, the slots after it in its run moved
/// back where a probe from their homes still finds them (linear probing's
/// deletion, with no tombstone).
fn unindex(heap: &mut Heap, idx: Value, mut s: usize) {
    let n = slots(heap, idx);
    let mut j = s;
    loop {
        set_slot(heap, idx, s, 0);
        loop {
            j = (j + 1) & (n - 1);
            let x = slot(heap, idx, j);
            if x == 0 {
                return;
            }
            let k = home(slot_hash(x), n);
            // Entry `x` may move to `s` if its home is not cyclically in
            // `(s, j]`.
            let stays = if s <= j { s < k && k <= j } else { s < k || k <= j };
            if !stays {
                set_slot(heap, idx, s, x);
                s = j;
                break;
            }
        }
    }
}

/// `t`'s index made anew from its entries, each rehashed first if
/// `rehash` (after a collection moved what its hashes hold): its entries
/// keep their places, so a walk goes on. The index emptied and used again
/// where it is the size wanted, so a rehash allocates nothing.
fn reindex(heap: &mut Heap, t: Value, rehash: bool) {
    let cap = capacity(heap, t);
    let old = heap.bloblet_slot(t, INDEX);
    let idx = if old.is_bloblet() && slots(heap, old) == 2 * cap {
        for w in 1..1 + 2 * cap {
            heap.set_raw_word(old, w, 0);
        }
        old
    } else {
        make_index(heap, 2 * cap)
    };
    let es = heap.bloblet_slot(t, ENTRIES);
    for i in 0..(heap.bloblet_slot(t, USED).as_fixnum() as usize) {
        let mut h = entry_hash(heap, es, i);
        if h.is_false() {
            continue;
        }
        if rehash {
            h = kept(key_hash(heap, t, entry_key(heap, es, i)));
            heap.obj_set(es, ENTRY_WORDS * i + HASH, h);
        }
        index_entry(heap, idx, h, i);
    }
    heap.set_bloblet_slot(t, INDEX, idx);
    if rehash {
        heap.set_bloblet_slot(t, STAMP, Value::fixnum(heap.move_count() as i64));
    }
}

/// `t`'s entries made `cap` places, its holes dropped, its entries kept in
/// order, and indexed anew: when it is full, or an ordered one's holes are
/// half. Its hashes are current (`fresh`).
fn rebuild(heap: &mut Heap, t: Value, cap: usize) {
    let old = heap.bloblet_slot(t, ENTRIES);
    let es = heap.make_vector(ENTRY_WORDS * cap, Value::FALSE);
    let mut n = 0;
    for i in 0..(heap.bloblet_slot(t, USED).as_fixnum() as usize) {
        let h = entry_hash(heap, old, i);
        if !h.is_false() {
            let (k, v) = (entry_key(heap, old, i), entry_val(heap, old, i));
            put_entry(heap, es, n, k, v, h);
            n += 1;
        }
    }
    heap.set_bloblet_slot(t, USED, Value::fixnum((n) as i64));
    heap.set_bloblet_slot(t, ENTRIES, es);
    bump(heap, t);
    reindex(heap, t, false);
}

/// `t`'s index made anew, if a collection may have moved what its hashes
/// hold.
fn fresh(heap: &mut Heap, t: Value) {
    let stamp = heap.bloblet_slot(t, STAMP);
    if !stamp.is_false() && stamp != Value::fixnum(heap.move_count() as i64) {
        reindex(heap, t, true);
    }
}

/// `t`'s count of changes to which entries it has where: each an entry
/// added, taken out or moved; not a value written over another.
fn bump(heap: &mut Heap, t: Value) {
    // A fixnum's range: more changes than a program makes in a century, so
    // no version is ever one a walk saw before.
    let n = heap.bloblet_slot(t, VERSION).as_fixnum();
    heap.set_bloblet_slot(t, VERSION, Value::fixnum(n + 1));
}

/// Where `key` is in `t`: `Ok((entry, slot))`, or `Err(slot)`, the empty
/// slot its probe ended at; and its hash as kept.
fn find(heap: &mut Heap, t: Value, key: Value) -> (Result<(usize, usize), usize>, Value) {
    fresh(heap, t);
    let plan = Plan::of(heap, t);
    let shape = plan.shape();
    let h = kept(plan.key_hash(heap, shape, key));
    debug_assert_eq!(h, kept(finish(plan.hash(heap, plan.start(), key, BASIS))), "a shape's hash is the plan's");
    let es = heap.bloblet_slot(t, ENTRIES);
    let idx = heap.bloblet_slot(t, INDEX);
    let n = slots(heap, idx);
    let mut s = home(h, n);
    loop {
        let x = slot(heap, idx, s);
        if x == 0 {
            return (Err(s), h);
        }
        let i = slot_entry(x);
        let found = slot_hash(x) == h && plan.same_key(heap, shape, entry_key(heap, es, i), key);
        debug_assert!(
            slot_hash(x) != h || found == plan.same(heap, plan.start(), entry_key(heap, es, i), key),
            "a shape's compare is the plan's"
        );
        if found {
            return (Ok((i, s)), h);
        }
        s = (s + 1) & (n - 1);
    }
}

/// `key`'s value in `t`, or `default`.
pub fn get(heap: &mut Heap, t: Value, key: Value, default: Value) -> Value {
    match find(heap, t, key).0 {
        Ok((i, _)) => entry_val(heap, heap.bloblet_slot(t, ENTRIES), i),
        Err(_) => default,
    }
}

/// `key`'s value in `t`, or `Value::ABSENT`: what a `tagcase` on
/// `mapping-lookup` reads in place of the sum it would make, and
/// `mapping-update!` before its procedure (`TODO.md` §324), so that neither
/// allocates. It is read at once, before anything else runs. Where it is
/// found, `t` notes the key and its entry, for `entry_set`.
pub fn entry(heap: &mut Heap, t: Value, key: Value) -> Value {
    match find(heap, t, key).0 {
        Ok((i, _)) => {
            heap.set_bloblet_slot(t, LAST_KEY, key);
            heap.set_bloblet_slot(t, LAST_ENTRY, Value::fixnum((i) as i64));
            let version = heap.bloblet_slot(t, VERSION);
            heap.set_bloblet_slot(t, LAST_VERSION, version);
            entry_val(heap, heap.bloblet_slot(t, ENTRIES), i)
        }
        Err(_) => Value::ABSENT,
    }
}

/// `value` written as `key`'s, `e` what `entry` gave for it before
/// `mapping-update!`'s procedure ran: to the entry `entry` noted, if that
/// is `key`'s (the same key object noted, and no entry added, taken out or
/// moved since), with no hash; else as `set` writes it. The procedure may
/// have deleted the key, emptied `t`, or looked another key up.
pub fn entry_set(heap: &mut Heap, t: Value, e: Value, key: Value, value: Value) {
    if e != Value::ABSENT
        && heap.bloblet_slot(t, LAST_KEY) == key
        && heap.bloblet_slot(t, LAST_VERSION) == heap.bloblet_slot(t, VERSION)
    {
        let i = heap.bloblet_slot(t, LAST_ENTRY).as_fixnum() as usize;
        let es = heap.bloblet_slot(t, ENTRIES);
        heap.obj_set(es, ENTRY_WORDS * i + VALUE, value);
        return;
    }
    set(heap, t, key, value);
}

/// `t` emptied, as `make` makes it; its stamp kept.
pub fn clear(heap: &mut Heap, t: Value) {
    let es = heap.make_vector(ENTRY_WORDS * FIRST_CAPACITY, Value::FALSE);
    let idx = make_index(heap, 2 * FIRST_CAPACITY);
    heap.set_bloblet_slot(t, ENTRIES, es);
    heap.set_bloblet_slot(t, INDEX, idx);
    heap.set_bloblet_slot(t, COUNT, Value::fixnum((0) as i64));
    heap.set_bloblet_slot(t, USED, Value::fixnum((0) as i64));
    heap.set_bloblet_slot(t, LAST_KEY, Value::FALSE);
    bump(heap, t);
}

pub fn has(heap: &mut Heap, t: Value, key: Value) -> bool {
    find(heap, t, key).0.is_ok()
}

pub fn count(heap: &Heap, t: Value) -> i64 {
    heap.bloblet_slot(t, COUNT).as_fixnum()
}

/// `key` given `value` in `t`, a new key's entry after the last; the
/// entries made twice the room when full (the holes of an ordered one
/// dropped in place, if they are half).
pub fn set(heap: &mut Heap, t: Value, key: Value, value: Value) {
    let (found, h) = find(heap, t, key);
    if let Ok((i, _)) = found {
        let es = heap.bloblet_slot(t, ENTRIES);
        heap.obj_set(es, ENTRY_WORDS * i + VALUE, value);
        return;
    }
    let (cap, used, n) = (capacity(heap, t), (heap.bloblet_slot(t, USED).as_fixnum() as usize), (heap.bloblet_slot(t, COUNT).as_fixnum() as usize));
    if used == cap {
        rebuild(heap, t, if 2 * n <= cap { cap } else { 2 * cap });
    }
    let used = heap.bloblet_slot(t, USED).as_fixnum() as usize;
    let es = heap.bloblet_slot(t, ENTRIES);
    put_entry(heap, es, used, key, value, h);
    let idx = heap.bloblet_slot(t, INDEX);
    index_entry(heap, idx, h, used);
    heap.set_bloblet_slot(t, USED, Value::fixnum((used + 1) as i64));
    heap.set_bloblet_slot(t, COUNT, Value::fixnum((n + 1) as i64));
    bump(heap, t);
}

/// `key` taken out of `t`, if it is there. In a mapping, the last entry
/// moved to its place, so the entries stay dense; in an ordered one, its
/// place left a hole, and the holes dropped, the entries kept in order,
/// once they are more than half.
pub fn delete(heap: &mut Heap, t: Value, key: Value) {
    let (Ok((i, s)), _) = find(heap, t, key) else { return };
    let es = heap.bloblet_slot(t, ENTRIES);
    let idx = heap.bloblet_slot(t, INDEX);
    unindex(heap, idx, s);
    let (used, n) = ((heap.bloblet_slot(t, USED).as_fixnum() as usize), (heap.bloblet_slot(t, COUNT).as_fixnum() as usize) - 1);
    heap.set_bloblet_slot(t, COUNT, Value::fixnum((n) as i64));
    bump(heap, t);
    if heap.bloblet_slot(t, ORDERED).is_false() {
        let last = used - 1;
        if i != last {
            let (k, v, h) = (entry_key(heap, es, last), entry_val(heap, es, last), entry_hash(heap, es, last));
            let s = slot_of(heap, idx, h, last);
            set_slot(heap, idx, s, slot_word(h, i));
            put_entry(heap, es, i, k, v, h);
        }
        put_entry(heap, es, last, Value::FALSE, Value::FALSE, Value::FALSE);
        heap.set_bloblet_slot(t, USED, Value::fixnum((last) as i64));
    } else {
        put_entry(heap, es, i, Value::FALSE, Value::FALSE, Value::FALSE);
        // Holes at the end are no entries' places.
        let mut used = used;
        while used > 0 && entry_hash(heap, es, used - 1).is_false() {
            used -= 1;
        }
        heap.set_bloblet_slot(t, USED, Value::fixnum((used) as i64));
        if 2 * (used - n) > used {
            let cap = capacity(heap, t);
            rebuild(heap, t, cap);
        }
    }
}

/// A walk (`mapping-walk`, `TODO.md` §324): a vector of its mapping, the
/// mapping's version when it began, and its place, `BEFORE` the first
/// entry, an entry's, or `AFTER` the last. It holds its mapping, so no
/// walk's place is read in another mapping; and each step checks the
/// version, so a walk fails once its mapping gains or loses an entry, or
/// one is moved, whatever the program does between steps.
const WALK_MAPPING: usize = 0;
const WALK_VERSION: usize = 1;
const WALK_PLACE: usize = 2;
const WALK_WORDS: usize = 3;
const BEFORE: i64 = -1;
const AFTER: i64 = -2;

/// Why a walk's step failed.
pub const WALK_CHANGED: &str = "mapping-walk: the mapping changed during the walk";
pub const WALK_NOWHERE: &str = "mapping-walk: the walk is at no entry";

/// A walk of `t`, before its first entry.
pub fn walk(heap: &mut Heap, t: Value) -> Value {
    let w = heap.make_vector(WALK_WORDS, Value::FALSE);
    heap.obj_set(w, WALK_MAPPING, t);
    // A mapping read from a file never changes (`mapfile`).
    let version = if crate::mapfile::is_mapped(heap, t) { Value::FALSE } else { heap.bloblet_slot(t, VERSION) };
    heap.obj_set(w, WALK_VERSION, version);
    heap.obj_set(w, WALK_PLACE, Value::fixnum(BEFORE));
    w
}

/// `w`'s mapping, if it has not changed since `w` began.
fn walked(heap: &Heap, w: Value) -> Result<Value, &'static str> {
    let t = heap.obj_ref(w, WALK_MAPPING);
    if crate::mapfile::is_mapped(heap, t) {
        return Ok(t);
    }
    if heap.obj_ref(w, WALK_VERSION) == heap.bloblet_slot(t, VERSION) { Ok(t) } else { Err(WALK_CHANGED) }
}

/// `w` moved to its mapping's next entry, the holes passed: whether there
/// is one. Past the last, it stays there.
pub fn walk_next(heap: &mut Heap, w: Value) -> Result<bool, &'static str> {
    let t = walked(heap, w)?;
    let at = heap.obj_ref(w, WALK_PLACE).as_fixnum();
    if at == AFTER {
        return Ok(false);
    }
    // A file's: its entries in their order, by their offsets.
    if crate::mapfile::is_mapped(heap, t) {
        let next = crate::mapfile::walk_next(heap, t, at)?;
        heap.obj_set(w, WALK_PLACE, Value::fixnum(next));
        return Ok(next != AFTER);
    }
    let (es, used) = (heap.bloblet_slot(t, ENTRIES), heap.bloblet_slot(t, USED).as_fixnum() as usize);
    let mut i = (at + 1) as usize;
    while i < used && entry_hash(heap, es, i).is_false() {
        i += 1;
    }
    let found = i < used;
    heap.obj_set(w, WALK_PLACE, Value::fixnum(if found { i as i64 } else { AFTER }));
    Ok(found)
}

/// The key and value of the entry `w` is at.
pub fn walk_entry(heap: &mut Heap, w: Value) -> Result<(Value, Value), &'static str> {
    let t = walked(heap, w)?;
    let at = heap.obj_ref(w, WALK_PLACE).as_fixnum();
    if at < 0 {
        return Err(WALK_NOWHERE);
    }
    // A file's, decoded.
    if crate::mapfile::is_mapped(heap, t) {
        return crate::mapfile::entry_at(heap, t, at);
    }
    // The version unchanged, the place the walk found is an entry still.
    let es = heap.bloblet_slot(t, ENTRIES);
    Ok((entry_key(heap, es, at as usize), entry_val(heap, es, at as usize)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// xorshift64: the same operations each run.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    /// `t`'s entries as a walk gives them.
    fn entries(heap: &mut Heap, t: Value) -> Vec<(Value, Value)> {
        let w = walk(heap, t);
        let mut out = Vec::new();
        while walk_next(heap, w).expect("unchanged") {
            out.push(walk_entry(heap, w).expect("at an entry"));
        }
        assert_eq!(walk_next(heap, w), Ok(false), "a walk past its last stays there");
        out
    }

    /// A model of a mapping's entries in their order: a new key's last; a
    /// delete moves the last into its place, or, ordered, keeps the rest.
    fn model_delete(m: &mut Vec<(i64, i64)>, k: i64, ordered: bool) {
        if let Some(i) = m.iter().position(|e| e.0 == k) {
            if ordered {
                m.remove(i);
            } else {
                m.swap_remove(i);
            }
        }
    }

    #[test]
    fn a_mapping_is_its_model_through_every_operation() {
        for ordered in [false, true] {
            let mut heap = Heap::new();
            let t = make(&mut heap, Value::fixnum(BY_VALUE), ordered);
            let mut m: Vec<(i64, i64)> = Vec::new();
            let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
            for step in 0..20000i64 {
                // Keys from a range that grows and shrinks, so the table
                // grows, empties, and probes through runs.
                let range = (1 + (step / 50) % 300) as u64;
                let k = (rng.next() % range) as i64;
                let fk = Value::fixnum(k);
                match rng.next() % 10 {
                    0..=4 => {
                        set(&mut heap, t, fk, Value::fixnum(step));
                        match m.iter_mut().find(|e| e.0 == k) {
                            Some(e) => e.1 = step,
                            None => m.push((k, step)),
                        }
                    }
                    5..=7 => {
                        delete(&mut heap, t, fk);
                        model_delete(&mut m, k, ordered);
                    }
                    8 => {
                        let want = m.iter().find(|e| e.0 == k).map_or(Value::ABSENT, |e| Value::fixnum(e.1));
                        assert_eq!(entry(&mut heap, t, fk), want, "step {step}");
                    }
                    _ => {}
                }
                if step % 4999 == 4998 {
                    clear(&mut heap, t);
                    m.clear();
                }
                assert_eq!(count(&heap, t), m.len() as i64, "step {step}");
                for probe in 0..range as i64 {
                    let want = m.iter().find(|e| e.0 == probe).map_or(Value::FALSE, |e| Value::fixnum(e.1));
                    assert_eq!(get(&mut heap, t, Value::fixnum(probe), Value::FALSE), want, "step {step}, key {probe}");
                }
                let order: Vec<(Value, Value)> = m.iter().map(|&(k, v)| (Value::fixnum(k), Value::fixnum(v))).collect();
                assert_eq!(entries(&mut heap, t), order, "ordered {ordered}, step {step}");
            }
        }
    }

    #[test]
    fn a_walk_fails_once_its_mapping_gains_or_loses_an_entry() {
        let mut heap = Heap::new();
        let t = make(&mut heap, Value::fixnum(BY_VALUE), false);
        for k in 0..3 {
            set(&mut heap, t, Value::fixnum(k), Value::fixnum(k));
        }
        let w = walk(&mut heap, t);
        assert_eq!(walk_entry(&mut heap, w), Err(WALK_NOWHERE));
        assert_eq!(walk_next(&mut heap, w), Ok(true));
        // A value written over another is no change; a key added is.
        set(&mut heap, t, Value::fixnum(0), Value::fixnum(9));
        assert_eq!(walk_entry(&mut heap, w), Ok((Value::fixnum(0), Value::fixnum(9))));
        set(&mut heap, t, Value::fixnum(7), Value::fixnum(7));
        assert_eq!(walk_next(&mut heap, w), Err(WALK_CHANGED));
        assert_eq!(walk_entry(&mut heap, w), Err(WALK_CHANGED));
        // A key deleted, and one missing deleted (no change).
        let w = walk(&mut heap, t);
        delete(&mut heap, t, Value::fixnum(42));
        assert_eq!(walk_next(&mut heap, w), Ok(true));
        delete(&mut heap, t, Value::fixnum(1));
        assert_eq!(walk_next(&mut heap, w), Err(WALK_CHANGED));
        // Emptied, even when empty.
        clear(&mut heap, t);
        let w = walk(&mut heap, t);
        clear(&mut heap, t);
        assert_eq!(walk_next(&mut heap, w), Err(WALK_CHANGED));
    }

    #[test]
    fn keys_by_identity_are_found_after_collections() {
        let mut heap = Heap::new();
        let t = make(&mut heap, Value::fixnum(BY_IDENTITY), false);
        let mut roots = vec![t];
        for i in 0..2000 {
            let k = heap.cons(Value::fixnum(i), Value::NULL);
            set(&mut heap, roots[0], k, Value::fixnum(i));
            roots.push(k);
            if i % 7 == 3 {
                let gone = roots.swap_remove(1 + (i as usize * 31) % (roots.len() - 1));
                delete(&mut heap, roots[0], gone);
            }
            if i % 97 == 0 {
                heap.collect(&mut [&mut roots]);
            } else if i % 13 == 0 {
                heap.collect_young(&mut [&mut roots]);
            }
        }
        let t = roots[0];
        assert_eq!(count(&heap, t), roots.len() as i64 - 1);
        for &k in &roots[1..] {
            assert_eq!(get(&mut heap, t, k, Value::FALSE), heap.car(k));
        }
        // An equal pair is another key.
        let other = heap.cons(Value::fixnum(5), Value::NULL);
        assert!(!has(&mut heap, t, other));
    }

    /// A description written as the checker writes one.
    fn desc(heap: &mut Heap, items: &[Value]) -> Value {
        heap.list_from(items)
    }

    /// A plan (`plan_of`) compares as its description does, for lists of
    /// ints, of strings, and a pair of an int and such a list, on keys equal
    /// and not; a table made of it is as one made of the description; a
    /// plan of a plan, or of a description compared whole, is itself; and
    /// what is no description is given back as it is (`%keys-plan` is a
    /// standard name a program may call).
    #[test]
    fn a_plan_compares_as_its_description_does() {
        let mut heap = Heap::new();
        let f = Value::fixnum;
        let name = desc(&mut heap, &[f(NAME), f(0)]);
        let ints_pair = desc(&mut heap, &[f(PAIR), f(BY_VALUE), name]);
        let ints = desc(&mut heap, &[f(NAMED), f(0), ints_pair]);
        let strs_pair = desc(&mut heap, &[f(PAIR), f(BY_STRING), name]);
        let strs = desc(&mut heap, &[f(NAMED), f(0), strs_pair]);
        let both = desc(&mut heap, &[f(PAIR), f(BY_VALUE), strs]);
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        for d in [ints, strs, both] {
            let p = plan_of(&mut heap, d);
            assert!(is_plan(&heap, p));
            assert_eq!(plan_of(&mut heap, p), p, "a plan's plan is itself");
            assert_eq!(description(&heap, p), d);
            for _ in 0..300 {
                let n = (rng.next() % 4) as usize;
                let mut make = |heap: &mut Heap, xs: &[u64]| -> Value {
                    let vs: Vec<Value> = xs
                        .iter()
                        .map(|&x| if d == ints { f(x as i64 - 2) } else { heap.make_string(&format!("s{x}")) })
                        .collect();
                    let l = heap.list_from(&vs);
                    if d == both { heap.cons(f(xs.len() as i64), l) } else { l }
                };
                let xs: Vec<u64> = (0..n).map(|_| rng.next() % 3).collect();
                let mut ys = xs.clone();
                if rng.next() % 2 == 0 {
                    match rng.next() % 3 {
                        0 if !ys.is_empty() => ys[0] = (ys[0] + 1) % 3,
                        1 => ys.push(1),
                        _ => {
                            ys.pop();
                        }
                    }
                }
                let (a, b) = (make(&mut heap, &xs), make(&mut heap, &ys));
                assert_eq!(same_key(&heap, p, a, b), same_key(&heap, d, a, b), "{xs:?} {ys:?}");
                assert_eq!(same_key(&heap, p, a, b), xs == ys);
            }
            // A table of the plan finds a key equal to the one it was given.
            let t = make(&mut heap, p, false);
            let k = desc(&mut heap, &[f(1), f(2)]);
            if d == ints {
                set(&mut heap, t, k, f(7));
                let k2 = desc(&mut heap, &[f(1), f(2)]);
                assert_eq!(get(&mut heap, t, k2, Value::FALSE), f(7));
            }
        }
        assert_eq!(plan_of(&mut heap, f(BY_STRING)), f(BY_STRING));
        let bare = desc(&mut heap, &[f(NAMED), f(0), name]);
        let short = desc(&mut heap, &[f(PAIR), f(BY_VALUE)]);
        let code = desc(&mut heap, &[f(99)]);
        let s = heap.make_string("x");
        let text = desc(&mut heap, &[s]);
        for junk in [name, bare, short, code, text, f(42), Value::NULL] {
            assert_eq!(plan_of(&mut heap, junk), junk, "no description, given back");
        }
    }
}
