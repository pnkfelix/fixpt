//! `eqv?` and `equal?`.

use crate::num::N;
use fixpt_hash::HashMap;
use fixpt_heap::{Heap, ObjType, Value};

/// `eq?` — identity. Fixnums, characters and the immediates compare by value
/// because they *are* their value; everything else compares by heap address.
pub fn eq(a: Value, b: Value) -> bool {
    a == b
}

/// `eqv?` — `eq?`, plus numbers and characters of the same exactness comparing
/// by value even when boxed.
pub fn eqv(heap: &Heap, a: Value, b: Value) -> bool {
    if a == b {
        return true;
    }
    match (N::load(heap, a), N::load(heap, b)) {
        (Some(x), Some(y)) => {
            // R7RS: eqv? is false for operands of differing exactness, even
            // when numerically equal -- (eqv? 2 2.0) is #f.
            x.is_exact() == y.is_exact() && x.num_eq(&y)
        }
        _ => {
            // Empty strings and vectors may or may not be eqv?; we say yes for
            // the empty ones, which is permitted and cheap.
            match (heap.obj_type(a), heap.obj_type(b)) {
                (Some(ObjType::String), Some(ObjType::String)) => {
                    heap.string_len(a) == 0 && heap.string_len(b) == 0
                }
                (Some(ObjType::Vector), Some(ObjType::Vector)) => {
                    heap.obj_len(a) == 0 && heap.obj_len(b) == 0
                }
                _ => false,
            }
        }
    }
}

/// `equal?` — structural, and terminating on cyclic input, as R7RS asks:
/// two values are equal when they unfold to the same tree, finite or not.
/// Their atoms compared by `eqv?`, and strings, `utf8`, bytevectors and
/// their slices by contents ([`structural`]).
pub fn equal(heap: &Heap, a: Value, b: Value) -> bool {
    structural(heap, a, b, scheme_atoms)
}

/// FX-26's `equal?` (`TODO.md` §321), of data at any region, cyclic or
/// not: [`structural`], its atoms as a table by value compares its keys
/// (`crate::eqtable`): numbers of one exactness by value, a float by its
/// bits (so `0.0` and `-0.0` are two, and a NaN is itself), strings,
/// `utf8` and bytevectors by contents, the rest by identity.
pub fn datum_equal(heap: &Heap, a: Value, b: Value) -> bool {
    structural(heap, a, b, datum_atoms)
}

/// Whether `a` and `b` unfold to the same tree: pairs and vectors part by
/// part, any other two by `atoms`. A work stack, not recursion, so a long
/// list takes no stack; and each two compounds compared are taken to be
/// equal from then on (a union-find of them, as Hopcroft and Karp's test
/// of two automata, and Adams and Dybvig's `equal?`), so a cycle is walked
/// once: what is reached again is equal if the rest is. Every assumption
/// is checked in its turn, and any difference found is the answer; there
/// are finitely many compounds, so it ends. Nothing is allocated in the
/// heap, so nothing moves while it looks.
fn structural(heap: &Heap, a: Value, b: Value, atoms: fn(&Heap, Value, Value) -> bool) -> bool {
    let vector = |v: Value| heap.obj_type(v) == Some(ObjType::Vector);
    let mut classes = Classes::default();
    let mut work = vec![(a, b)];
    while let Some((a, b)) = work.pop() {
        if a == b {
            continue;
        }
        if a.is_pair() && b.is_pair() {
            if !classes.joined(a, b) {
                work.push((heap.cdr(a), heap.cdr(b)));
                work.push((heap.car(a), heap.car(b)));
            }
        } else if vector(a) && vector(b) {
            let n = heap.obj_len(a);
            if n != heap.obj_len(b) {
                return false;
            }
            if !classes.joined(a, b) {
                work.extend((0..n).rev().map(|i| (heap.obj_ref(a, i), heap.obj_ref(b, i))));
            }
        } else if !atoms(heap, a, b) {
            return false;
        }
    }
    true
}

/// The compounds taken to be equal, as classes: each one's parent, a
/// class's root its own.
#[derive(Default)]
struct Classes {
    parent: HashMap<u64, u64>,
}

impl Classes {
    fn root(&mut self, x: u64) -> u64 {
        let mut r = x;
        while let Some(&p) = self.parent.get(&r) {
            r = p;
        }
        // Each on the way made a child of the root.
        let mut y = x;
        while y != r {
            let p = self.parent[&y];
            self.parent.insert(y, r);
            y = p;
        }
        r
    }

    /// Whether `a` and `b` are taken to be equal already; if not, they
    /// are from now on.
    fn joined(&mut self, a: Value, b: Value) -> bool {
        let (x, y) = (self.root(a.raw()), self.root(b.raw()));
        if x == y {
            return true;
        }
        self.parent.insert(x, y);
        false
    }
}

/// Two atoms, as Scheme's `equal?` compares them: `eqv?`, or the same
/// contents.
fn scheme_atoms(heap: &Heap, a: Value, b: Value) -> bool {
    eqv(heap, a, b) || contents(heap, a, b)
}

/// Two atoms, as FX-26's `equal?` compares them.
fn datum_atoms(heap: &Heap, a: Value, b: Value) -> bool {
    if a == b {
        return true;
    }
    match (N::load(heap, a), N::load(heap, b)) {
        (Some(N::Flo(x)), Some(N::Flo(y))) => x.to_bits() == y.to_bits(),
        (Some(x), Some(y)) => x.is_exact() && y.is_exact() && x.num_eq(&y),
        (Some(_), None) | (None, Some(_)) => false,
        (None, None) => contents(heap, a, b),
    }
}

/// Whether `a` and `b` are strings, `utf8` (`TODO.md` §306), bytevectors,
/// or slices of strings or bytes (`TODO.md` §310), of the same contents.
fn contents(heap: &Heap, a: Value, b: Value) -> bool {
    if heap.is_utf8(a) && heap.is_utf8(b) {
        return heap.utf8_eq(a, b);
    }
    // A slice: its piece's, a whole buffer of the same contents equal to it.
    if heap.is_view_slice(a) || heap.is_view_slice(b) {
        return match (heap.str_span(a).is_some() && heap.str_span(b).is_some(), heap.bytes_span(a).is_some() && heap.bytes_span(b).is_some()) {
            (true, _) => heap.str_chars(a) == heap.str_chars(b),
            (_, true) => heap.bytes_of(a) == heap.bytes_of(b),
            _ => false,
        };
    }
    match (heap.obj_type(a), heap.obj_type(b)) {
        (Some(ObjType::String), Some(ObjType::String)) => {
            let n = heap.string_len(a);
            n == heap.string_len(b) && (0..n).all(|i| heap.string_ref(a, i) == heap.string_ref(b, i))
        }
        (Some(ObjType::Bytevector), Some(ObjType::Bytevector)) => {
            let n = heap.bytevector_len(a);
            n == heap.bytevector_len(b) && (0..n).all(|i| heap.bytevector_ref(a, i) == heap.bytevector_ref(b, i))
        }
        _ => false,
    }
}
