//! Interned data (`TODO.md` §51): immutable, acyclic data made canonical,
//! as symbols are, so that equal data a program quotes are one object,
//! whichever machine made them, and `eq?` on them says what `equal?` would.
//! R7RS leaves `(eq? '(a) '(a))` unspecified, so sharing is allowed.
//!
//! Hash-consing, bottom up: a pair is found by its car and cdr once those
//! are interned, a string, float or vector by its contents (a vector's
//! elements interned), a keyword by its name, a whole `utf8` or a
//! bytevector by its bytes. Symbols and immediates are canonical already.
//!
//! The table is in the heap, so that an image keeps it (`dump-heap`): the
//! global of a symbol of its own, a vector `[stamp, count, buckets]`;
//! `buckets` a vector of chains, an entry a weak pair (`make_weak_pair`) of
//! the object and the next entry (or `#f`). Weak: what only the table holds,
//! a quote in code since redefined, say, is collected, and its entry dropped
//! (`docs/research/weak-references.md`). A pair's hash is of its parts'
//! addresses, which a collection moves (and an image loaded, spliced or
//! copied), so the table is stamped with the heap's count of moves
//! (`Heap::move_count`) when it was last hashed, and an intern that
//! finds the count moved relinks every entry still alive first, as an
//! `eqtable` does (`fixpt_runtime::eqtable`). Allocation never collects
//! outside a safepoint, so nothing moves during an intern.

use super::Heap;
use crate::value::{ObjType, Value};

const STAMP: usize = 0;
const COUNT: usize = 1;
const BUCKETS: usize = 2;

/// The global the table is in.
const TABLE: &str = "%fx26-interned-data";

/// A keyword's kind, and its name's field (`layout`'s `keyword`).
const KEYWORD: u8 = crate::layout::kind("keyword");
const KEYWORD_NAME: usize = 2;

fn mix(h: u64, x: u64) -> u64 {
    // SplitMix64's finalizer, over the running hash and the next word.
    let mut z = h ^ x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

impl Heap {
    /// The keyword of name `sym`, a symbol: `#:name`, the one object of it,
    /// interned.
    pub fn make_keyword(&mut self, sym: Value) -> Value {
        let k = self.make_frozen(KEYWORD, &[sym]);
        self.intern_datum(k)
    }

    /// Whether `v` is a whole `utf8`, not a slice: one a quote may hold.
    fn is_whole_utf8(&self, v: Value) -> bool {
        self.is_utf8(v) && !self.utf8_is_slice(v)
    }

    /// Whether `v` is a keyword.
    pub fn is_keyword(&self, v: Value) -> bool {
        v.is_bloblet() && !v.is_suffix_ref() && self.bloblet_kind(v) == KEYWORD
    }

    /// Keyword `k`'s name, a symbol.
    pub fn keyword_symbol(&self, k: Value) -> Value {
        debug_assert!(self.is_keyword(k), "{k:?} is not a keyword");
        self.bloblet_slot(k, KEYWORD_NAME)
    }

    /// `v`, data nothing will write and no cycle runs through, made the one
    /// object equal to it: the interned one if there is one, else `v`
    /// itself (or, of a pair or vector whose parts were not interned, a
    /// copy over the interned parts), interned from now on.
    pub fn intern_datum(&mut self, v: Value) -> Value {
        // A list's spine in a loop, last pair first, so that a long list
        // takes no stack (TODO §229); only nesting in the cars recurses.
        if v.is_pair() {
            let mut spine = Vec::new();
            let mut p = v;
            while p.is_pair() {
                spine.push(p);
                p = self.cdr(p);
            }
            let mut d = self.intern_datum(p);
            for &pair in spine.iter().rev() {
                let (a, old_d) = (self.car(pair), self.cdr(pair));
                let ia = self.intern_datum(a);
                let candidate = if ia == a && d == old_d { pair } else { self.cons(ia, d) };
                d = self.intern_one(candidate);
            }
            return d;
        }
        // A whole `utf8` by its bytes (`#utf8"…"`); a slice is not quoted
        // text, and stays itself.
        let candidate = if self.is_keyword(v) || self.is_whole_utf8(v) {
            v
        } else {
            match self.obj_type(v) {
                // A bytevector a quote holds (`#u8"…"`, `#u8(…)`) is
                // `(bytevectorof const)`: nothing writes it.
                Some(ObjType::String | ObjType::Flonum | ObjType::Bytevector) => v,
                Some(ObjType::Vector) => {
                    let items: Vec<Value> = (0..self.obj_len(v)).map(|i| self.obj_ref(v, i)).collect();
                    let canon: Vec<Value> = items.iter().map(|x| self.intern_datum(*x)).collect();
                    if canon == items { v } else { self.vector_from(&canon) }
                }
                _ => return v,
            }
        };
        self.intern_one(candidate)
    }

    /// Whether `v` is the interned object (`intern_datum`) itself: so data
    /// nothing will write and no cycle runs through, its parts interned
    /// too, as a quote's constant is. Read only: by its hash in its bucket
    /// if the table is hashed as the heap is now, else in every bucket.
    pub fn is_interned(&self, v: Value) -> bool {
        let Some(sym) = self.interned(TABLE) else { return false };
        let t = self.global(self.symbol_global_slot(sym));
        if self.obj_type(t) != Some(ObjType::Vector) {
            return false;
        }
        let buckets = self.obj_ref(t, BUCKETS);
        let len = self.obj_len(buckets);
        let current = self.obj_ref(t, STAMP).as_fixnum() == self.move_count() as i64;
        let in_bucket = |b: usize| {
            let mut e = self.obj_ref(buckets, b);
            while !e.is_false() {
                if self.weak_car(e) == Some(v) {
                    return true;
                }
                e = self.weak_cdr(e);
            }
            false
        };
        if current {
            in_bucket((self.datum_hash(v) % len as u64) as usize)
        } else {
            (0..len).any(in_bucket)
        }
    }

    /// `candidate`, its parts interned already: the interned object equal
    /// to it, or, if none, itself, interned from now on.
    fn intern_one(&mut self, candidate: Value) -> Value {
        let t = self.interned_table();
        let h = self.datum_hash(candidate);
        let buckets = self.obj_ref(t, BUCKETS);
        let n = self.obj_len(buckets);
        let b = (h % n as u64) as usize;
        let mut e = self.obj_ref(buckets, b);
        while !e.is_false() {
            if let Some(o) = self.weak_car(e)
                && self.datum_same(o, candidate)
            {
                return o;
            }
            e = self.weak_cdr(e);
        }
        let entry = self.make_weak_pair(candidate, self.obj_ref(buckets, b));
        self.obj_set(buckets, b, entry);
        let count = self.obj_ref(t, COUNT).as_fixnum() + 1;
        self.obj_set(t, COUNT, Value::fixnum(count));
        if count as usize > 2 * n {
            self.interned_relink(t, 4 * n);
        }
        candidate
    }

    /// The table, made if there is none, its entries hashed as their parts'
    /// addresses are now.
    fn interned_table(&mut self) -> Value {
        let sym = self.intern(TABLE);
        let slot = self.symbol_global_slot(sym);
        let t = self.global(slot);
        if self.obj_type(t) != Some(ObjType::Vector) {
            let buckets = self.make_vector(64, Value::FALSE);
            let t = self.make_vector(3, Value::FALSE);
            self.obj_set(t, STAMP, Value::fixnum(self.move_count() as i64));
            self.obj_set(t, COUNT, Value::fixnum(0));
            self.obj_set(t, BUCKETS, buckets);
            self.set_global(slot, t);
            return t;
        }
        if self.obj_ref(t, STAMP).as_fixnum() != self.move_count() as i64 {
            let n = self.obj_len(self.obj_ref(t, BUCKETS));
            self.interned_relink(t, n);
        }
        t
    }

    /// Every entry of table `t` still alive linked into `n` new buckets by
    /// its hash now, the dead dropped, and the table stamped and counted.
    fn interned_relink(&mut self, t: Value, n: usize) {
        let old = self.obj_ref(t, BUCKETS);
        let mut entries = Vec::new();
        for i in 0..self.obj_len(old) {
            let mut e = self.obj_ref(old, i);
            while !e.is_false() {
                if let Some(o) = self.weak_car(e) {
                    entries.push((e, o));
                }
                e = self.weak_cdr(e);
            }
        }
        let buckets = self.make_vector(n, Value::FALSE);
        for &(e, o) in &entries {
            let b = (self.datum_hash(o) % n as u64) as usize;
            self.set_weak_cdr(e, self.obj_ref(buckets, b));
            self.obj_set(buckets, b, e);
        }
        self.obj_set(t, BUCKETS, buckets);
        self.obj_set(t, COUNT, Value::fixnum(entries.len() as i64));
        self.obj_set(t, STAMP, Value::fixnum(self.move_count() as i64));
    }

    /// How many data are interned and alive now: for tests and reports.
    pub fn interned_count(&mut self) -> usize {
        let t = self.interned_table();
        self.obj_ref(t, COUNT).as_fixnum() as usize
    }

    /// An interned object's hash: of a pair's parts' addresses, a string's
    /// characters, a float's bits, a vector's elements' addresses, a
    /// bytevector's or `utf8`'s bytes.
    fn datum_hash(&self, o: Value) -> u64 {
        if o.is_pair() {
            return mix(mix(1, self.car(o).raw()), self.cdr(o).raw());
        }
        match self.obj_type(o) {
            Some(ObjType::String) => mix(2, crate::heap::string_hash_of(&self.string_to_rust(o)) as u64),
            Some(ObjType::Flonum) => mix(3, self.flonum_value(o).to_bits()),
            Some(ObjType::Vector) => (0..self.obj_len(o)).fold(4, |h, i| mix(h, self.obj_ref(o, i).raw())),
            _ if self.is_keyword(o) => mix(5, self.keyword_symbol(o).raw()),
            _ if self.is_whole_utf8(o) => self.utf8_text(o).iter().fold(6, |h, b| mix(h, *b as u64)),
            Some(ObjType::Bytevector) => self.bytevector_to_vec(o).iter().fold(7, |h, b| mix(h, *b as u64)),
            _ => 0,
        }
    }

    /// Whether interned `o` and candidate `c` are equal: the same parts (by
    /// identity, both interned), characters or bits.
    fn datum_same(&self, o: Value, c: Value) -> bool {
        if self.is_keyword(o) || self.is_keyword(c) {
            return self.is_keyword(o) && self.is_keyword(c) && self.keyword_symbol(o) == self.keyword_symbol(c);
        }
        if o.is_pair() || c.is_pair() {
            return o.is_pair() && c.is_pair() && self.car(o) == self.car(c) && self.cdr(o) == self.cdr(c);
        }
        if self.is_whole_utf8(o) || self.is_whole_utf8(c) {
            return self.is_whole_utf8(o) && self.is_whole_utf8(c) && self.utf8_text(o) == self.utf8_text(c);
        }
        match (self.obj_type(o), self.obj_type(c)) {
            (Some(ObjType::String), Some(ObjType::String)) => self.string_to_rust(o) == self.string_to_rust(c),
            (Some(ObjType::Flonum), Some(ObjType::Flonum)) => self.flonum_value(o).to_bits() == self.flonum_value(c).to_bits(),
            (Some(ObjType::Bytevector), Some(ObjType::Bytevector)) => self.bytevector_to_vec(o) == self.bytevector_to_vec(c),
            (Some(ObjType::Vector), Some(ObjType::Vector)) => {
                self.obj_len(o) == self.obj_len(c) && (0..self.obj_len(o)).all(|i| self.obj_ref(o, i) == self.obj_ref(c, i))
            }
            _ => false,
        }
    }
}
