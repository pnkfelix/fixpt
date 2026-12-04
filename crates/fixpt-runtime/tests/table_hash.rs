//! A table's hash of a frozen key, fixed (`TODO.md` §337, 4): the values
//! `fx26.md`'s specification gives ("The hash of a key"), computed apart
//! from the runtime's code (in Python, from that text), so that a change
//! to the hash, or to a representation it folds in, fails here, not in a
//! file some program kept.

use fixpt_heap::{layout, Heap, Value};
use fixpt_runtime::eqtable;
use fixpt_runtime::num::{store_i128, N};

/// A list of `xs`, in order.
fn list(h: &mut Heap, xs: &[Value]) -> Value {
    xs.iter().rev().fold(Value::NULL, |l, &x| h.cons(x, l))
}

fn n(i: i64) -> Value {
    Value::fixnum(i)
}

/// `key`'s hash in a table of keys described by `d`.
fn hash(h: &mut Heap, d: Value, key: Value) -> u32 {
    let t = eqtable::make(h, d, false);
    eqtable::key_hash(h, t, key)
}

#[test]
fn a_key_s_hash_is_the_one_specified() {
    let mut h = Heap::new();
    // A list of values compared by value: `(9 0 (7 1 (10 0)))`.
    let name = list(&mut h, &[n(10), n(0)]);
    let pair = list(&mut h, &[n(7), n(1), name]);
    let values = list(&mut h, &[n(9), n(0), pair]);
    let big = N::big(num_bigint::BigInt::from(1u8) << 70usize).store(&mut h);
    let (neg, f, e) = (store_i128(&mut h, -(1 << 62)), h.make_flonum(1.5), Value::char('é'));
    let (foo, bar) = (h.intern("foo"), h.intern("bar"));
    let kw = h.make_keyword(bar);
    let key = list(&mut h, &[n(1), n(-2), big, neg, f, e, Value::TRUE, Value::FALSE, Value::UNIT, foo, kw]);
    assert_eq!(hash(&mut h, values, key), 709_520_992, "a list of values");
    assert_eq!(hash(&mut h, values, Value::NULL), 685_286_117, "the empty list");
    let s = h.make_string("héllo");
    assert_eq!(hash(&mut h, n(2), s), 1_472_820_488, "a string");
    let u = h.make_utf8("héllo");
    assert_eq!(hash(&mut h, n(3), u), 4_198_468_525, "a utf8");
    let b = h.make_bytevector(&[0, 255, 7]);
    assert_eq!(hash(&mut h, n(4), b), 188_881_169, "a bytevector");
    // A sum, `(6 (a 1) (b 2))`, its value `(sum b "x")`.
    let (a, bt) = (h.intern("a"), h.intern("b"));
    let arm_a = list(&mut h, &[a, n(1)]);
    let arm_b = list(&mut h, &[bt, n(2)]);
    let sum = list(&mut h, &[n(6), arm_a, arm_b]);
    let x = h.make_string("x");
    let v = h.make_frozen(layout::kind("sum"), &[bt, x]);
    assert_eq!(hash(&mut h, sum, v), 2_485_724_452, "a sum");
    // A product, `(5 1 2)`, of `7` and `"ab"`.
    let product = list(&mut h, &[n(5), n(1), n(2)]);
    let ab = h.make_string("ab");
    let p = h.make_frozen(layout::kind("product"), &[n(7), ab]);
    assert_eq!(hash(&mut h, product, p), 811_010_116, "a product");
}
