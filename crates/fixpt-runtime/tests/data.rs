//! Data as bytes (`fixpt_runtime::data`, `TODO.md` §337, 3), in the heap:
//! values written and read back; the same bytes whatever was shared; a
//! part equal to an earlier one a reference; cycles and gensyms refused;
//! the reader's type checked, ranges too, with the shape's fingerprint;
//! large integers, long lists and deep trees with no recursion; and bytes
//! cut short or changed, each refused or read as a value of the type,
//! never a panic.

use fixpt_heap::{layout, Heap, Value};
use fixpt_runtime::data::{decode, encode, Plan, Unwritable, HEADER};
use fixpt_runtime::num::N;
use num_bigint::BigInt;

fn n(i: i64) -> Value {
    Value::fixnum(i)
}

fn list(h: &mut Heap, xs: &[Value]) -> Value {
    xs.iter().rev().fold(Value::NULL, |l, &x| h.cons(x, l))
}

/// The description of a list of `elem`: `(9 0 (7 elem (10 0)))`.
fn list_of(h: &mut Heap, elem: Value) -> Value {
    let name = list(h, &[n(10), n(0)]);
    let pair = list(h, &[n(7), elem, name]);
    list(h, &[n(9), n(0), pair])
}

fn plan(h: &Heap, d: Value) -> Plan {
    Plan::of(h, d).expect("a description")
}

/// `b` read as the type `d` describes.
fn dec(h: &mut Heap, d: Value, b: &[u8]) -> Result<Value, usize> {
    let p = plan(h, d);
    decode(h, &p, b)
}

fn bytes(h: &Heap, d: Value, x: Value) -> Vec<u8> {
    encode(h, &plan(h, d), x).expect("of the type").expect("writable")
}

/// `x` written, read back and written again: the same bytes.
fn round_trip(h: &mut Heap, d: Value, x: Value) -> Value {
    let b = bytes(h, d, x);
    let p = plan(h, d);
    let y = decode(h, &p, &b).expect("read back");
    assert_eq!(bytes(h, d, y), b, "the value read is the value written");
    y
}

const INT: i64 = 11;
const U8: i64 = 13;
const F64: i64 = 19;
const F32: i64 = 20;
const CHAR: i64 = 21;
const BOOL: i64 = 22;
const UNIT: i64 = 24;
const SYMBOL: i64 = 25;
const KEYWORD: i64 = 26;

/// A product of one of each, and its description, its fields labeled.
fn sample(h: &mut Heap) -> (Value, Value) {
    let ints = list_of(h, n(INT));
    let (a, b) = (h.intern("a"), h.intern("b"));
    let arm_a = list(h, &[a, n(INT)]);
    let arm_b = list(h, &[b, n(2)]);
    let sum = list(h, &[n(6), arm_b, arm_a]);
    let parts = [ints, n(2), n(3), n(4), sum, n(SYMBOL), n(KEYWORD), n(CHAR), n(F64), n(BOOL), n(UNIT), n(F32)];
    let mut fields = vec![n(5)];
    for (i, p) in parts.into_iter().enumerate() {
        let label = h.intern(&format!("f{i}"));
        fields.push(list(h, &[label, p]));
    }
    let d = list(h, &fields);
    let big = N::big(BigInt::from(1u8) << 200usize).store(h);
    let xs = list(h, &[n(1), n(-2), big, n(0)]);
    let (s, u) = (h.make_string("héllo"), h.make_utf8("wörld"));
    let bv = h.make_bytevector(&[0, 255, 7]);
    let x = h.make_string("x");
    let v = h.make_frozen(layout::kind("sum"), &[b, x]);
    let foo = h.intern("foo");
    let bar = h.intern("bar");
    let kw = h.make_keyword(bar);
    let f = h.make_flonum(-1.5);
    let fields = [xs, s, u, bv, v, foo, kw, Value::char('é'), f, Value::TRUE, Value::UNIT, Value::f32(2.5)];
    (h.make_frozen(layout::kind("product"), &fields), d)
}

#[test]
fn a_value_of_each_kind_is_read_back() {
    let mut h = Heap::new();
    let (x, d) = sample(&mut h);
    let y = round_trip(&mut h, d, x);
    assert_eq!(h.string_len(h.bloblet_value(y, 1)), 5);
    assert_eq!(h.bloblet_value(y, 7), Value::char('é'));
    assert_eq!(h.flonum_value(h.bloblet_value(y, 8)), -1.5);
    assert_eq!(h.bloblet_value(y, 5), h.intern("foo"), "a symbol read back interned");
}

#[test]
fn the_bytes_are_the_value_s_not_its_sharing() {
    let mut h = Heap::new();
    let d = list_of(&mut h, n(2));
    // One string three times, and three strings alike.
    let s = h.make_string("a string");
    let shared = list(&mut h, &[s, s, s]);
    let (s1, s2, s3) = (h.make_string("a string"), h.make_string("a string"), h.make_string("a string"));
    let apart = list(&mut h, &[s1, s2, s3]);
    let b = bytes(&h, d, shared);
    assert_eq!(b, bytes(&h, d, apart));
    // The first in full, the others references to it (its number, 1: the
    // first pair is 0).
    let body = &b[HEADER..];
    assert_eq!(body.windows(2).filter(|w| *w == [0x00, 0x01]).count(), 2, "{body:x?}");
    // Equal lists, one a reference: `((1 2) (1 2))`.
    let ints = list_of(&mut h, n(INT));
    let dd = list_of(&mut h, ints);
    let (p, q) = (list(&mut h, &[n(1), n(2)]), list(&mut h, &[n(1), n(2)]));
    let pq = list(&mut h, &[p, q]);
    let pp = list(&mut h, &[p, p]);
    assert_eq!(bytes(&h, dd, pq), bytes(&h, dd, pp));
    let y = round_trip(&mut h, dd, pq);
    assert_eq!(h.car(y), h.car(h.cdr(y)), "decoded once, shared");
}

#[test]
fn a_cycle_and_a_gensym_are_refused() {
    let mut h = Heap::new();
    let d = list_of(&mut h, n(INT));
    let p = list(&mut h, &[n(1), n(2)]);
    h.set_cdr(h.cdr(p), p);
    assert_eq!(encode(&h, &plan(&h, d), p), Ok(Err(Unwritable::Cyclic)));
    let syms = list_of(&mut h, n(SYMBOL));
    let seed = h.intern("seed");
    let g = h.make_gensym("g", seed);
    let l = list(&mut h, &[g]);
    assert_eq!(encode(&h, &plan(&h, syms), l), Ok(Err(Unwritable::Gensym)));
}

#[test]
fn the_reader_s_type_is_checked() {
    let mut h = Heap::new();
    let (ints, bytes_) = (list_of(&mut h, n(INT)), list_of(&mut h, n(U8)));
    let small = list(&mut h, &[n(1), n(255)]);
    let large = list(&mut h, &[n(1), n(300)]);
    // Integers one shape: a list of u8 read as one of int, and back where
    // each is in range; 300 refused where it is.
    let b = bytes(&h, bytes_, small);
    assert!(dec(&mut h, ints, &b).is_ok());
    let b = bytes(&h, ints, large);
    let at = dec(&mut h, bytes_, &b).expect_err("300 is no u8");
    assert_eq!(b[at], 0x01, "at the integer: {at} in {b:x?}");
    // Another shape: refused by the fingerprint.
    let strings = list_of(&mut h, n(2));
    assert_eq!(dec(&mut h, strings, &b), Err(4));
    assert_eq!(dec(&mut h, ints, b"FXE"), Err(0));
    // Something after the value.
    let mut more = bytes(&h, ints, small);
    more.push(0x09);
    assert_eq!(dec(&mut h, ints, &more), Err(more.len() - 1));
}

#[test]
fn large_integers_and_their_edges() {
    let mut h = Heap::new();
    let d = list_of(&mut h, n(INT));
    let mut xs = Vec::new();
    for b in [0, 6, 7, 13, 14, 59, 60, 61, 62, 63, 64, 126, 127, 128, 300] {
        let p = BigInt::from(1u8) << b as usize;
        for x in [p.clone() - 1, p.clone(), -p.clone(), -p - 1] {
            xs.push(N::big(x).store(&mut h));
        }
    }
    let l = list(&mut h, &xs);
    let y = round_trip(&mut h, d, l);
    let mut v = y;
    for x in xs {
        let (a, b) = (N::load(&h, x).unwrap().to_bigint().unwrap(), N::load(&h, h.car(v)).unwrap().to_bigint().unwrap());
        assert_eq!(a, b);
        v = h.cdr(v);
    }
}

#[test]
fn long_lists_and_deep_trees_with_no_recursion() {
    let mut h = Heap::new();
    let d = list_of(&mut h, n(INT));
    let xs: Vec<Value> = (0..1_000_000).map(n).collect();
    let l = list(&mut h, &xs);
    round_trip(&mut h, d, l);
    // A tree of pairs, `(9 0 (7 (10 0) (10 0)))`, 200,000 deep in its `car`.
    let name = list(&mut h, &[n(10), n(0)]);
    let pair = list(&mut h, &[n(7), name, name]);
    let tree = list(&mut h, &[n(9), n(0), pair]);
    let deep = (0..200_000).fold(Value::NULL, |t, _| h.cons(t, Value::NULL));
    round_trip(&mut h, tree, deep);
}

#[test]
fn bytes_cut_short_or_changed_are_refused_or_of_the_type() {
    let mut h = Heap::new();
    let (x, d) = sample(&mut h);
    let good = bytes(&h, d, x);
    let p = plan(&h, d);
    for cut in 0..good.len() {
        assert!(decode(&mut h, &p, &good[..cut]).is_err(), "cut at {cut}");
    }
    let mut read = 0;
    for i in HEADER..good.len() {
        for b in 0..=255u8 {
            let mut bad = good.clone();
            bad[i] = b;
            if let Ok(y) = decode(&mut h, &p, &bad) {
                // Of the type: it writes, and reads back.
                bytes(&h, d, y);
                read += 1;
            }
        }
    }
    assert!(read > 0, "some changes still read: other values of the type");
}
