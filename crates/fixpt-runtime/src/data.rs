//! Data in a binary form (`TODO.md` §337, 3; kayak's `fixpt-fast-data.md`):
//! `(data->bytes T x)` and `(bytes->data T b)`, frozen data of type `T`
//! written as bytes and read back, the same value the same bytes on every
//! machine, run and version (`docs/fx26.md`, "Data as bytes", says the
//! format; this is it).
//!
//! `T` reaches the runtime as its *data description*, a datum the checkers
//! derive as they derive a table's key description (`keys.rs`,
//! `eqtable`'s comment), but with each atom's kind written out, so that
//! decoding gives what `T` says, never another kind: `2` a string, `3` a
//! `utf8`, `4` a bytevector, `11`…`27` an atom of kind `Kind`, `(8 k …)` a
//! union of atoms; `(5 (label d) …)` a product, its fields labeled (as the
//! evaluator written in FX-26 keeps a product, and as its shape is named),
//! `(6 (tag d) …)` a sum, `(7 a d)` a pair or `nil`, `(9 n d)` and `(10 n)`
//! a recursive type, as there.
//!
//! The bytes: `FXD`, the version (1), the fingerprint of `T`'s *shape*
//! (FNV-1a 64, little-endian; `shape`: every integer type one "integer",
//! so that data written at `(listof u8)` reads at `(listof int)`, a value
//! out of the reader's range `bad` where it is); then the value, each part
//! a tag byte and what follows it. A part equal in structure to one written
//! earlier (a symbol, keyword, string, `utf8`, bytevector, pair, product or
//! sum) is written as a reference back to it, its number among those
//! written in full, in the order they began (the user's, 2026-12-04, "found
//! by hashing"): canonical, so the bytes depend on the value alone, never
//! on what a compiler shared. A sum's tag is its arm's number among `T`'s
//! arms in the order of their names. Cyclic data is refused (a later
//! version encodes cycles); so is a gensym, whose identity no bytes keep.
//!
//! Decoding checks everything, the bytes being from outside: each part
//! against `T`, an integer against its type's range, UTF-8, lengths, the
//! end; a reference only to a part already made (so no cycle is made) and
//! checked against the type where it is read. Nothing recurses on the
//! value: both directions keep their own stacks.

use crate::num::{bignum_i128, store_i128, N};
use fixpt_hash::HashMap;
use fixpt_heap::{layout, Heap, ObjType, Value};
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};

/// The format's first bytes and version.
const MAGIC: &[u8; 3] = b"FXD";
const VERSION: u8 = 1;
/// The header: magic, version, the shape's fingerprint.
pub const HEADER: usize = 12;

/// The description's codes (the module's comment).
const D_STRING: i64 = 2;
const D_UTF8: i64 = 3;
const D_BYTEVECTOR: i64 = 4;
const D_PRODUCT: i64 = 5;
const D_SUM: i64 = 6;
const D_PAIR: i64 = 7;
const D_KINDS: i64 = 8;
const D_NAMED: i64 = 9;
const D_NAME: i64 = 10;

/// The tags of the bytes.
const T_REF: u8 = 0x00;
const T_INT: u8 = 0x01;
const T_F64: u8 = 0x03;
const T_F32: u8 = 0x04;
const T_CHAR: u8 = 0x05;
const T_FALSE: u8 = 0x06;
const T_TRUE: u8 = 0x07;
const T_UNIT: u8 = 0x08;
const T_NIL: u8 = 0x09;
const T_SYMBOL: u8 = 0x0a;
const T_KEYWORD: u8 = 0x0b;
const T_STRING: u8 = 0x0c;
const T_UTF8: u8 = 0x0d;
const T_BYTEVECTOR: u8 = 0x0e;
const T_PAIR: u8 = 0x0f;
const T_PRODUCT: u8 = 0x10;
const T_SUM: u8 = 0x11;

const PRODUCT_KIND: u8 = layout::kind("product");
const SUM_KIND: u8 = layout::kind("sum");

/// An atom's kind, as a data description names it, `11` on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Int,
    I8,
    U8,
    I32,
    U32,
    I64,
    U64,
    Nat,
    F64,
    F32,
    Char,
    Bool,
    False,
    Unit,
    Symbol,
    Keyword,
    Nil,
}

const KINDS: [Kind; 17] = [
    Kind::Int,
    Kind::I8,
    Kind::U8,
    Kind::I32,
    Kind::U32,
    Kind::I64,
    Kind::U64,
    Kind::Nat,
    Kind::F64,
    Kind::F32,
    Kind::Char,
    Kind::Bool,
    Kind::False,
    Kind::Unit,
    Kind::Symbol,
    Kind::Keyword,
    Kind::Nil,
];

impl Kind {
    fn of_code(c: i64) -> Option<Kind> {
        usize::try_from(c - 11).ok().and_then(|i| KINDS.get(i).copied())
    }

    fn code(self) -> i64 {
        11 + KINDS.iter().position(|k| *k == self).expect("a kind") as i64
    }

    /// Its code in the shape: every integer type one.
    fn shape(self) -> i64 {
        match self {
            Kind::Int | Kind::I8 | Kind::U8 | Kind::I32 | Kind::U32 | Kind::I64 | Kind::U64 | Kind::Nat => 11,
            k => k.code(),
        }
    }

    /// The integers of the kind, as an inclusive range of `i128`, `None`
    /// for any (`int`), or for no integer kind.
    fn range(self) -> Option<(i128, i128)> {
        Some(match self {
            Kind::I8 => (-128, 127),
            Kind::U8 => (0, 255),
            Kind::I32 => (i128::from(i32::MIN), i128::from(i32::MAX)),
            Kind::U32 => (0, i128::from(u32::MAX)),
            Kind::I64 => (i128::from(i64::MIN), i128::from(i64::MAX)),
            Kind::U64 => (0, i128::from(u64::MAX)),
            _ => return None,
        })
    }

    fn is_integer(self) -> bool {
        self.shape() == 11
    }
}

/// A description compiled: its parts, each at an index, a name's the index
/// of what it names.
enum Node {
    /// One of these kinds of atom.
    Atoms(Vec<Kind>),
    Str,
    Utf8,
    Bytes,
    Product(Vec<usize>),
    /// The arms, in the order of their names, which is their numbers'.
    Sum(Vec<Arm>),
    /// A pair, its `car`'s and `cdr`'s, or `nil`.
    Pair(usize, usize),
}

struct Arm {
    tag: Value,
    name: String,
    node: usize,
}

/// A data description compiled, and its shape's fingerprint.
pub struct Plan {
    nodes: Vec<Node>,
    start: usize,
    fingerprint: u64,
}

/// Why a description is not one: no program makes one (the checkers do),
/// so this is a fault, said.
fn malformed(d: Value) -> String {
    format!("data->bytes: no data description: {d:?}")
}

/// List `l`'s items, if it is a proper list.
fn items(heap: &Heap, mut l: Value) -> Option<Vec<Value>> {
    let mut out = Vec::new();
    while l.is_pair() {
        out.push(heap.car(l));
        l = heap.cdr(l);
    }
    (l == Value::NULL).then_some(out)
}

impl Plan {
    /// The nodes of a pair's `car` and `cdr`, where the description is one
    /// (`(7 k v)`, a mapping file's keys' and values').
    pub fn pair_parts(&self) -> Option<(usize, usize)> {
        match self.nodes[self.start] {
            Node::Pair(k, v) => Some((k, v)),
            _ => None,
        }
    }

    /// The shape's fingerprint.
    pub fn fingerprint(&self) -> u64 {
        self.fingerprint
    }

    /// Description `d` compiled.
    pub fn of(heap: &Heap, d: Value) -> Result<Plan, String> {
        let mut c = Compiler { heap, nodes: Vec::new(), names: Vec::new() };
        let start = c.part(d).ok_or_else(|| malformed(d))?;
        let mut shape = Vec::new();
        shape_of(heap, d, &mut shape).ok_or_else(|| malformed(d))?;
        Ok(Plan { nodes: c.nodes, start, fingerprint: crate::prim::fingerprint(shape) })
    }
}

/// Plans compiled, kept while nothing in the heap moves (`Heap::move_count`
/// unchanged): until then a description's address is the one description,
/// and a plan's tags (symbols) are where they were. A runtime's own, so a
/// lookup in a mapping read from a file, or a `data->bytes` in a loop,
/// compiles its description once between collections, not each call.
#[derive(Default)]
pub struct PlanCache {
    stamp: u64,
    plans: Vec<(u64, std::rc::Rc<Plan>)>,
}

impl PlanCache {
    /// Description `d`'s plan.
    pub fn get(&mut self, heap: &Heap, d: Value) -> Result<std::rc::Rc<Plan>, String> {
        if self.stamp != heap.move_count() {
            self.plans.clear();
            self.stamp = heap.move_count();
        }
        if let Some((_, p)) = self.plans.iter().find(|(raw, _)| *raw == d.raw()) {
            return Ok(p.clone());
        }
        let p = std::rc::Rc::new(Plan::of(heap, d)?);
        // A few descriptions at once, mostly one: the oldest dropped.
        if self.plans.len() == 8 {
            self.plans.remove(0);
        }
        self.plans.push((d.raw(), p.clone()));
        Ok(p)
    }
}

struct Compiler<'h> {
    heap: &'h Heap,
    nodes: Vec<Node>,
    names: Vec<(i64, usize)>,
}

impl Compiler<'_> {
    fn part(&mut self, d: Value) -> Option<usize> {
        let heap = self.heap;
        let at = self.nodes.len();
        if d.is_fixnum() {
            let node = match d.as_fixnum() {
                D_STRING => Node::Str,
                D_UTF8 => Node::Utf8,
                D_BYTEVECTOR => Node::Bytes,
                c => Node::Atoms(vec![Kind::of_code(c)?]),
            };
            self.nodes.push(node);
            return Some(at);
        }
        let all = items(heap, d)?;
        let (head, rest) = all.split_first()?;
        if !head.is_fixnum() {
            return None;
        }
        match head.as_fixnum() {
            D_KINDS => {
                let ks = rest.iter().map(|k| k.is_fixnum().then(|| Kind::of_code(k.as_fixnum())).flatten()).collect::<Option<Vec<_>>>()?;
                self.nodes.push(Node::Atoms(ks));
            }
            D_PRODUCT => {
                self.nodes.push(Node::Product(Vec::new()));
                let mut fs = Vec::new();
                for f in rest {
                    let [label, d] = items(heap, *f)?[..] else { return None };
                    if heap.obj_type(label) != Some(ObjType::Symbol) {
                        return None;
                    }
                    fs.push(self.part(d)?);
                }
                self.nodes[at] = Node::Product(fs);
            }
            D_SUM => {
                self.nodes.push(Node::Sum(Vec::new()));
                let mut arms = Vec::new();
                for a in rest {
                    let [tag, d] = items(heap, *a)?[..] else { return None };
                    if heap.obj_type(tag) != Some(ObjType::Symbol) {
                        return None;
                    }
                    let node = self.part(d)?;
                    arms.push(Arm { tag, name: heap.symbol_name(tag), node });
                }
                arms.sort_by(|a, b| a.name.cmp(&b.name));
                if arms.windows(2).any(|w| w[0].name == w[1].name) {
                    return None;
                }
                self.nodes[at] = Node::Sum(arms);
            }
            D_PAIR => {
                let [a, b] = rest[..] else { return None };
                self.nodes.push(Node::Pair(0, 0));
                let (a, b) = (self.part(a)?, self.part(b)?);
                self.nodes[at] = Node::Pair(a, b);
            }
            D_NAMED => {
                let [n, body] = rest[..] else { return None };
                if !n.is_fixnum() || items(heap, body).and_then(|b| b.first().copied()) == Some(Value::fixnum(D_NAME)) {
                    return None;
                }
                self.names.push((n.as_fixnum(), at));
                let i = self.part(body);
                self.names.pop();
                return i;
            }
            D_NAME => {
                let [n] = rest[..] else { return None };
                return self.names.iter().rev().find(|(m, _)| Value::fixnum(*m) == n).map(|(_, i)| *i);
            }
            _ => return None,
        }
        Some(at)
    }
}

/// Description `d`'s shape written onto `out`, canonically: lists in
/// brackets, integers and symbols tagged; every integer kind one, a union's
/// kinds sorted and one alone as the atom it is, a sum's arms in the order
/// of their names, a product's fields labeled, in their order.
fn shape_of(heap: &Heap, d: Value, out: &mut Vec<u8>) -> Option<()> {
    let int = |out: &mut Vec<u8>, n: i64| {
        out.push(b'i');
        sleb_i128(out, i128::from(n));
    };
    if d.is_fixnum() {
        let c = d.as_fixnum();
        int(out, Kind::of_code(c).map_or(c, Kind::shape));
        return Some(());
    }
    let all = items(heap, d)?;
    let (head, rest) = all.split_first()?;
    if !head.is_fixnum() {
        return None;
    }
    if head.as_fixnum() == D_KINDS {
        let mut ks = rest.iter().map(|k| k.is_fixnum().then(|| Kind::of_code(k.as_fixnum())).flatten().map(Kind::shape)).collect::<Option<Vec<_>>>()?;
        ks.sort_unstable();
        ks.dedup();
        if let [k] = ks[..] {
            int(out, k);
            return Some(());
        }
        out.push(b'(');
        int(out, D_KINDS);
        ks.into_iter().for_each(|k| int(out, k));
        out.push(b')');
        return Some(());
    }
    out.push(b'(');
    int(out, head.as_fixnum());
    if matches!(head.as_fixnum(), D_SUM | D_PRODUCT) {
        let mut arms = Vec::new();
        for a in rest {
            let [tag, d] = items(heap, *a)?[..] else { return None };
            if heap.obj_type(tag) != Some(ObjType::Symbol) {
                return None;
            }
            arms.push((heap.symbol_name(tag), d));
        }
        if head.as_fixnum() == D_SUM {
            arms.sort_by(|a, b| a.0.cmp(&b.0));
        }
        for (name, d) in arms {
            out.push(b'(');
            out.push(b's');
            uleb(out, name.len() as u64);
            out.extend_from_slice(name.as_bytes());
            shape_of(heap, d, out)?;
            out.push(b')');
        }
    } else {
        for x in rest {
            shape_of(heap, *x, out)?;
        }
    }
    out.push(b')');
    Some(())
}

// ---------------------------------------------------------------- numbers

fn uleb(out: &mut Vec<u8>, mut n: u64) {
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        if n == 0 {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}

fn sleb_i128(out: &mut Vec<u8>, mut n: i128) {
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        let done = (n == 0 && b & 0x40 == 0) || (n == -1 && b & 0x40 != 0);
        out.push(if done { b } else { b | 0x80 });
        if done {
            return;
        }
    }
}

fn sleb_big(out: &mut Vec<u8>, n: &BigInt) {
    let (seven, minus_one) = (BigInt::from(0x7f), BigInt::from(-1));
    let mut n = n.clone();
    loop {
        let b = (&n & &seven).to_u8().expect("seven bits");
        n >>= 7;
        let done = (n.is_zero() && b & 0x40 == 0) || (n == minus_one && b & 0x40 != 0);
        out.push(if done { b } else { b | 0x80 });
        if done {
            return;
        }
    }
}

// ---------------------------------------------------------------- encoding

/// Why a value has no bytes.
#[derive(Debug, PartialEq, Eq)]
pub enum Unwritable {
    /// It holds a cycle.
    Cyclic,
    /// It holds a gensym.
    Gensym,
}

/// FX-26's unit, as the runtime has it: the symbol `#u` (`runtime.scm`'s
/// `%fx26-unit`), or the immediate some primitives give.
fn is_unit(unit: Option<Value>, v: Value) -> bool {
    v == Value::UNIT || Some(v) == unit
}

/// What a part is, by its representation: a part a reference may stand
/// for, or an atom. Unit, the symbol `#u`, is an atom, never referred to.
fn is_node(heap: &Heap, unit: Option<Value>, v: Value) -> bool {
    !is_unit(unit, v) && is_node_shaped(heap, v)
}

fn is_node_shaped(heap: &Heap, v: Value) -> bool {
    v.is_pair()
        || (v.is_bloblet() && matches!(heap.bloblet_kind(v), PRODUCT_KIND | SUM_KIND))
        || heap.is_keyword(v)
        || heap.is_utf8(v)
        || matches!(heap.obj_type(v), Some(ObjType::Symbol | ObjType::String | ObjType::Bytevector))
}

/// Atom `v` written onto `out`, by its representation; `None` if it is no
/// atom the format has.
fn write_atom(heap: &Heap, unit: Option<Value>, v: Value, out: &mut Vec<u8>) -> Option<()> {
    if is_unit(unit, v) {
        out.push(T_UNIT);
    } else if v.is_fixnum() {
        out.push(T_INT);
        sleb_i128(out, i128::from(v.as_fixnum()));
    } else if v.is_char() {
        out.push(T_CHAR);
        uleb(out, u64::from(u32::from(v.as_char())));
    } else if v.is_f32() {
        out.push(T_F32);
        out.extend_from_slice(&v.as_f32().to_bits().to_le_bytes());
    } else if v == Value::FALSE {
        out.push(T_FALSE);
    } else if v == Value::TRUE {
        out.push(T_TRUE);
    } else if v == Value::NULL {
        out.push(T_NIL);
    } else {
        match heap.obj_type(v)? {
            ObjType::Flonum => {
                out.push(T_F64);
                out.extend_from_slice(&heap.flonum_value(v).to_bits().to_le_bytes());
            }
            ObjType::Bignum => {
                out.push(T_INT);
                match bignum_i128(heap, v) {
                    Some(n) => sleb_i128(out, n),
                    None => sleb_big(out, &N::load(heap, v)?.to_bigint()?),
                }
            }
            _ => return None,
        }
    }
    Some(())
}

/// A symbol's name, or `Gensym`.
fn interned_name(heap: &Heap, sym: Value) -> Result<String, Unwritable> {
    if heap.gensym_parts(sym).is_some() {
        return Err(Unwritable::Gensym);
    }
    Ok(heap.symbol_name(sym))
}

/// Node `v`'s own bytes, written in full (its children not): its tag and
/// contents. A leaf's are all it is.
fn leaf_bytes(heap: &Heap, v: Value, out: &mut Vec<u8>) -> Result<(), Unwritable> {
    let text = |out: &mut Vec<u8>, tag: u8, bytes: &[u8]| {
        out.push(tag);
        uleb(out, bytes.len() as u64);
        out.extend_from_slice(bytes);
    };
    if heap.is_keyword(v) {
        text(out, T_KEYWORD, interned_name(heap, heap.keyword_symbol(v))?.as_bytes());
    } else if heap.is_utf8(v) {
        text(out, T_UTF8, heap.utf8_text(v));
    } else {
        match heap.obj_type(v) {
            Some(ObjType::Symbol) => text(out, T_SYMBOL, interned_name(heap, v)?.as_bytes()),
            Some(ObjType::String) => {
                let s: String = (0..heap.string_len(v)).map(|i| heap.string_ref(v, i)).collect();
                text(out, T_STRING, s.as_bytes());
            }
            Some(ObjType::Bytevector) => text(out, T_BYTEVECTOR, heap.bytes_text(v).expect("a bytevector")),
            _ => unreachable!("a leaf"),
        }
    }
    Ok(())
}

/// The parts of node `v` that are parts of the value: a pair's two, a
/// product's fields, a sum's value (its tag is its arm's, not a part).
fn parts(heap: &Heap, v: Value) -> Vec<Value> {
    if v.is_pair() {
        return vec![heap.car(v), heap.cdr(v)];
    }
    if v.is_bloblet() {
        return match heap.bloblet_kind(v) {
            PRODUCT_KIND => (0..heap.bloblet_len(v)).map(|i| heap.bloblet_value(v, i)).collect(),
            SUM_KIND => vec![heap.bloblet_value(v, 1)],
            _ => Vec::new(),
        };
    }
    Vec::new()
}

/// Each node of `x` numbered by its structure (the first pass): two nodes
/// equal in structure, one number. Keyed by object, so a shared object is
/// walked once.
fn number(heap: &Heap, unit: Option<Value>, x: Value) -> Result<HashMap<u64, u32>, Unwritable> {
    let mut ids: HashMap<u64, u32> = HashMap::default();
    let mut by_key: HashMap<Vec<u8>, u32> = HashMap::default();
    let mut on_path: fixpt_hash::HashSet<u64> = Default::default();
    let mut stack = vec![(x, false)];
    while let Some((v, expanded)) = stack.pop() {
        if !is_node(heap, unit, v) || (!expanded && ids.contains_key(&v.raw())) {
            continue;
        }
        if !expanded {
            if !on_path.insert(v.raw()) {
                return Err(Unwritable::Cyclic);
            }
            stack.push((v, true));
            for p in parts(heap, v).into_iter().rev() {
                if is_node(heap, unit, p) && !ids.contains_key(&p.raw()) {
                    if on_path.contains(&p.raw()) {
                        return Err(Unwritable::Cyclic);
                    }
                    stack.push((p, false));
                }
            }
            continue;
        }
        // Its key: its own bytes, its tag's, and its parts', a node's by
        // its number.
        let mut key = Vec::new();
        let ps = parts(heap, v);
        if v.is_pair() {
            key.push(T_PAIR);
        } else if v.is_bloblet() && heap.bloblet_kind(v) == PRODUCT_KIND {
            key.push(T_PRODUCT);
            uleb(&mut key, ps.len() as u64);
        } else if v.is_bloblet() && heap.bloblet_kind(v) == SUM_KIND {
            key.push(T_SUM);
            key.extend_from_slice(&heap.bloblet_value(v, 0).raw().to_le_bytes());
        } else {
            leaf_bytes(heap, v, &mut key)?;
        }
        for p in ps {
            if is_node(heap, unit, p) {
                key.push(0xff);
                key.extend_from_slice(&ids[&p.raw()].to_le_bytes());
            } else if write_atom(heap, unit, p, &mut key).is_none() {
                key.push(0xfe);
                key.extend_from_slice(&p.raw().to_le_bytes());
            }
        }
        let next = by_key.len() as u32;
        let id = *by_key.entry(key).or_insert(next);
        ids.insert(v.raw(), id);
        on_path.remove(&v.raw());
    }
    Ok(ids)
}

/// `x`, of the type `plan` describes, as bytes; or why it has none. `Err`
/// for a value not of the type, which the checkers rule out.
pub fn encode(heap: &Heap, plan: &Plan, x: Value) -> Result<Result<Vec<u8>, Unwritable>, String> {
    encode_part(heap, plan, plan.start, x, true)
}

/// `x` as the part of `plan` at node `start` describes it: the value's
/// bytes, after the header if `header` (a mapping's file keeps its keys and
/// values with none, its own header naming their shape: `mapfile`).
pub fn encode_part(heap: &Heap, plan: &Plan, start: usize, x: Value, header: bool) -> Result<Result<Vec<u8>, Unwritable>, String> {
    let unit = heap.interned("#u");
    let ids = match number(heap, unit, x) {
        Ok(ids) => ids,
        Err(why) => return Ok(Err(why)),
    };
    let mut out = Vec::with_capacity(64);
    if header {
        out.extend_from_slice(MAGIC);
        out.push(VERSION);
        out.extend_from_slice(&plan.fingerprint.to_le_bytes());
    }
    // Each structure written in full, its number among those so written.
    let mut written: HashMap<u32, u64> = HashMap::default();
    let mut count = 0u64;
    let ill = |v: Value| format!("data->bytes: {v:?} is not of the type described");
    let mut stack = vec![(x, start)];
    while let Some((v, n)) = stack.pop() {
        // A reference, where it is a node written already.
        if is_node(heap, unit, v) {
            let id = ids[&v.raw()];
            if let Some(&k) = written.get(&id) {
                out.push(T_REF);
                uleb(&mut out, k);
                continue;
            }
        }
        match &plan.nodes[n] {
            Node::Atoms(ks) => {
                if !ks.iter().any(|k| admits(heap, unit, *k, v)) {
                    return Err(ill(v));
                }
                let as_unit = ks.contains(&Kind::Unit) && is_unit(unit, v);
                if !as_unit && (matches!(heap.obj_type(v), Some(ObjType::Symbol)) || heap.is_keyword(v)) {
                    // Numbered, as decoding numbers each; the symbol `#u`
                    // never referred to, being unit's too.
                    if is_node(heap, unit, v) {
                        written.insert(ids[&v.raw()], count);
                    }
                    count += 1;
                    if let Err(why) = leaf_bytes(heap, v, &mut out) {
                        return Ok(Err(why));
                    }
                } else {
                    write_atom(heap, unit, v, &mut out).ok_or_else(|| ill(v))?;
                }
            }
            Node::Str | Node::Utf8 | Node::Bytes => {
                let ok = match plan.nodes[n] {
                    Node::Str => heap.obj_type(v) == Some(ObjType::String),
                    Node::Utf8 => heap.is_utf8(v),
                    _ => heap.obj_type(v) == Some(ObjType::Bytevector),
                };
                if !ok {
                    return Err(ill(v));
                }
                written.insert(ids[&v.raw()], count);
                count += 1;
                leaf_bytes(heap, v, &mut out).map_err(|_| ill(v))?;
            }
            Node::Pair(_, _) if v == Value::NULL => out.push(T_NIL),
            Node::Pair(a, d) => {
                if !v.is_pair() {
                    return Err(ill(v));
                }
                written.insert(ids[&v.raw()], count);
                count += 1;
                out.push(T_PAIR);
                stack.push((heap.cdr(v), *d));
                stack.push((heap.car(v), *a));
            }
            Node::Product(fs) => {
                if !(v.is_bloblet() && heap.bloblet_kind(v) == PRODUCT_KIND && heap.bloblet_len(v) == fs.len()) {
                    return Err(ill(v));
                }
                written.insert(ids[&v.raw()], count);
                count += 1;
                out.push(T_PRODUCT);
                for (i, f) in fs.iter().enumerate().rev() {
                    stack.push((heap.bloblet_value(v, i), *f));
                }
            }
            Node::Sum(arms) => {
                if !(v.is_bloblet() && heap.bloblet_kind(v) == SUM_KIND) {
                    return Err(ill(v));
                }
                let tag = heap.bloblet_value(v, 0);
                let k = arms.iter().position(|a| a.tag == tag).ok_or_else(|| ill(v))?;
                written.insert(ids[&v.raw()], count);
                count += 1;
                out.push(T_SUM);
                uleb(&mut out, k as u64);
                stack.push((heap.bloblet_value(v, 1), arms[k].node));
            }
        }
    }
    Ok(Ok(out))
}

/// Whether atom `v` is of kind `k`: an integer in its range too; `unit`
/// the symbol `#u`, if there is one.
fn admits(heap: &Heap, unit: Option<Value>, k: Kind, v: Value) -> bool {
    if k.is_integer() {
        let exact = v.is_fixnum() || heap.obj_type(v) == Some(ObjType::Bignum);
        if !exact {
            return false;
        }
        let n = if v.is_fixnum() { Some(i128::from(v.as_fixnum())) } else { bignum_i128(heap, v) };
        return match (k, n) {
            (Kind::Int, _) => true,
            (Kind::Nat, Some(n)) => n >= 0,
            (Kind::Nat, None) => N::load(heap, v).and_then(|n| n.to_bigint()).is_some_and(|b| b.sign() != num_bigint::Sign::Minus),
            (k, Some(n)) => k.range().is_some_and(|(lo, hi)| lo <= n && n <= hi),
            (_, None) => false,
        };
    }
    match k {
        Kind::F64 => heap.obj_type(v) == Some(ObjType::Flonum),
        Kind::F32 => v.is_f32(),
        Kind::Char => v.is_char(),
        Kind::Bool => v.is_boolean(),
        Kind::False => v == Value::FALSE,
        Kind::Unit => is_unit(unit, v),
        Kind::Nil => v == Value::NULL,
        Kind::Keyword => heap.is_keyword(v),
        Kind::Symbol => heap.obj_type(v) == Some(ObjType::Symbol),
        _ => unreachable!("an integer kind, above"),
    }
}

// ---------------------------------------------------------------- decoding

/// Whether an atom of tag `tag` may be of kind `k`.
fn tag_fits(tag: u8, k: Kind) -> bool {
    match tag {
        T_INT => k.is_integer(),
        T_F64 => k == Kind::F64,
        T_F32 => k == Kind::F32,
        T_CHAR => k == Kind::Char,
        T_FALSE => matches!(k, Kind::Bool | Kind::False),
        T_TRUE => k == Kind::Bool,
        T_UNIT => k == Kind::Unit,
        T_NIL => k == Kind::Nil,
        _ => false,
    }
}

/// The bytes being read, and where.
struct Reader<'b> {
    bytes: &'b [u8],
    at: usize,
}

impl Reader<'_> {
    fn byte(&mut self) -> Result<u8, usize> {
        let b = *self.bytes.get(self.at).ok_or(self.at)?;
        self.at += 1;
        Ok(b)
    }

    fn uleb(&mut self) -> Result<u64, usize> {
        let start = self.at;
        let mut n: u64 = 0;
        for shift in (0..64).step_by(7) {
            let b = self.byte()?;
            let low = u64::from(b & 0x7f);
            if shift == 63 && low > 1 {
                return Err(start);
            }
            n |= low << shift;
            if b & 0x80 == 0 {
                return Ok(n);
            }
        }
        Err(start)
    }

    /// A length, at most what is left.
    fn len(&mut self) -> Result<usize, usize> {
        let start = self.at;
        let n = self.uleb()?;
        usize::try_from(n).ok().filter(|n| *n <= self.bytes.len() - self.at).ok_or(start)
    }

    fn take(&mut self, n: usize) -> Result<&[u8], usize> {
        let s = self.bytes.get(self.at..self.at + n).ok_or(self.at)?;
        self.at += n;
        Ok(s)
    }

    /// A signed integer, any size.
    fn sleb(&mut self, heap: &mut Heap) -> Result<Value, usize> {
        let mut groups = Vec::new();
        loop {
            let b = self.byte()?;
            groups.push(b & 0x7f);
            if b & 0x80 == 0 {
                break;
            }
        }
        let negative = groups.last().is_some_and(|g| g & 0x40 != 0);
        if groups.len() * 7 <= 126 {
            let mut n: i128 = 0;
            for (i, g) in groups.iter().enumerate() {
                n |= i128::from(*g) << (7 * i);
            }
            if negative {
                n -= 1i128 << (7 * groups.len());
            }
            return Ok(store_i128(heap, n));
        }
        let mut n = BigInt::zero();
        for g in groups.iter().rev() {
            n = (n << 7usize) + BigInt::from(*g);
        }
        if negative {
            n -= BigInt::from(1u8) << (7 * groups.len());
        }
        Ok(N::big(n).store(heap))
    }
}

/// A compound being decoded: its number among the references, what it is,
/// the parts made, and the descriptions of those still to come, last first.
struct Frame {
    index: usize,
    what: Building,
    made: Vec<Value>,
    want: Vec<usize>,
}

enum Building {
    Pair,
    Product,
    Sum(Value),
}

/// The bytes `b`, decoded as the type `plan` describes: its value, or the
/// offset of the first byte found wrong.
pub fn decode(heap: &mut Heap, plan: &Plan, b: &[u8]) -> Result<Value, usize> {
    if b.len() < HEADER || &b[..3] != MAGIC || b[3] != VERSION {
        return Err(0);
    }
    if b[4..HEADER] != plan.fingerprint.to_le_bytes() {
        return Err(4);
    }
    decode_part(heap, plan, plan.start, b, HEADER)
}

/// The value at `b[at..]`, all of the rest, as the part of `plan` at node
/// `start` describes it, no header; or the offset in `b` of the first byte
/// found wrong.
pub fn decode_part(heap: &mut Heap, plan: &Plan, start: usize, b: &[u8], at: usize) -> Result<Value, usize> {
    let mut r = Reader { bytes: b, at };
    let unit = heap.intern("#u");
    // What each reference stands for: made, or still being made.
    let mut refs: Vec<Option<Value>> = Vec::new();
    let mut stack: Vec<Frame> = Vec::new();
    let mut checked: fixpt_hash::HashSet<(u64, usize)> = Default::default();
    let mut want = Some(start);
    loop {
        // The next part's description, or a compound completed.
        let n = match want.take() {
            Some(n) => n,
            None => match stack.last_mut().and_then(|f| f.want.pop()) {
                Some(n) => n,
                None => {
                    let Some(f) = stack.pop() else { unreachable!("a value delivered ends the loop") };
                    let v = match f.what {
                        Building::Pair => heap.cons(f.made[0], f.made[1]),
                        Building::Product => heap.make_frozen(PRODUCT_KIND, &f.made),
                        Building::Sum(tag) => heap.make_frozen(SUM_KIND, &[tag, f.made[0]]),
                    };
                    refs[f.index] = Some(v);
                    match deliver(&mut stack, v) {
                        Some(v) => return finished(&r, v),
                        None => continue,
                    }
                }
            },
        };
        let at = r.at;
        let tag = r.byte()?;
        let node = &plan.nodes[n];
        let atom = |k: Kind| matches!(node, Node::Atoms(ks) if ks.contains(&k));
        let v = match tag {
            T_REF => {
                let k = r.uleb()?;
                let v = usize::try_from(k).ok().and_then(|k| refs.get(k).copied().flatten()).ok_or(at)?;
                // A reference stands for a symbol or keyword where it is an
                // atom, never for unit.
                let fits = match node {
                    Node::Atoms(ks) => ks.iter().any(|k| matches!(k, Kind::Symbol | Kind::Keyword) && admits(heap, Some(unit), *k, v)),
                    _ => conforms(heap, Some(unit), plan, v, n, &mut checked),
                };
                if !fits {
                    return Err(at);
                }
                v
            }
            T_INT | T_F64 | T_F32 | T_CHAR | T_FALSE | T_TRUE | T_UNIT | T_NIL => {
                let v = match tag {
                    T_INT => r.sleb(heap)?,
                    T_F64 => {
                        let w = r.take(8)?.try_into().expect("eight bytes");
                        heap.make_flonum(f64::from_bits(u64::from_le_bytes(w)))
                    }
                    T_F32 => Value::f32(f32::from_bits(u32::from_le_bytes(r.take(4)?.try_into().expect("four bytes")))),
                    T_CHAR => {
                        let c = r.uleb()?;
                        Value::char(u32::try_from(c).ok().and_then(char::from_u32).ok_or(at + 1)?)
                    }
                    T_FALSE => Value::FALSE,
                    T_TRUE => Value::TRUE,
                    T_UNIT => unit,
                    _ => Value::NULL,
                };
                // By the tag, not the value: the symbol `#u` is unit too, and
                // `#t` a `bool`, never a `false`.
                let fits = match node {
                    Node::Atoms(ks) => ks.iter().any(|k| tag_fits(tag, *k) && admits(heap, Some(unit), *k, v)),
                    Node::Pair(..) => v == Value::NULL,
                    _ => false,
                };
                if !fits {
                    return Err(at);
                }
                v
            }
            T_SYMBOL | T_KEYWORD | T_STRING | T_UTF8 | T_BYTEVECTOR => {
                let fits = match tag {
                    T_SYMBOL => atom(Kind::Symbol),
                    T_KEYWORD => atom(Kind::Keyword),
                    T_STRING => matches!(node, Node::Str),
                    T_UTF8 => matches!(node, Node::Utf8),
                    _ => matches!(node, Node::Bytes),
                };
                if !fits {
                    return Err(at);
                }
                let len = r.len()?;
                let text_at = r.at;
                let bytes = r.take(len)?;
                let v = if tag == T_BYTEVECTOR {
                    let bv = heap.make_bytevector(bytes);
                    heap.freeze_bloblet(bv, false, true);
                    bv
                } else {
                    let text = std::str::from_utf8(bytes).map_err(|e| text_at + e.valid_up_to())?;
                    match tag {
                        T_SYMBOL => heap.intern(text),
                        T_KEYWORD => {
                            let s = heap.intern(text);
                            heap.make_keyword(s)
                        }
                        T_STRING => heap.make_string(text),
                        _ => heap.make_utf8(text),
                    }
                };
                refs.push(Some(v));
                v
            }
            T_PAIR | T_PRODUCT | T_SUM => {
                let (what, mut parts) = match (tag, node) {
                    (T_PAIR, Node::Pair(a, d)) => (Building::Pair, vec![*a, *d]),
                    (T_PRODUCT, Node::Product(fs)) => (Building::Product, fs.clone()),
                    (T_SUM, Node::Sum(arms)) => {
                        let k = r.uleb()?;
                        let arm = usize::try_from(k).ok().and_then(|k| arms.get(k)).ok_or(at + 1)?;
                        (Building::Sum(arm.tag), vec![arm.node])
                    }
                    _ => return Err(at),
                };
                parts.reverse();
                refs.push(None);
                stack.push(Frame { index: refs.len() - 1, what, made: Vec::new(), want: parts });
                continue;
            }
            _ => return Err(at),
        };
        if let Some(v) = deliver(&mut stack, v) {
            return finished(&r, v);
        }
    }
}

/// `v`, a part made, given to the compound it is a part of; or, if none, the
/// value decoded.
fn deliver(stack: &mut [Frame], v: Value) -> Option<Value> {
    match stack.last_mut() {
        Some(f) => {
            f.made.push(v);
            None
        }
        None => Some(v),
    }
}

/// The value decoded, if nothing follows it.
fn finished(r: &Reader, v: Value) -> Result<Value, usize> {
    if r.at == r.bytes.len() { Ok(v) } else { Err(r.at) }
}

/// Whether `v`, a value decoded already, is of the type at node `n`, read
/// again where a reference stands for it; each (value, node) once.
fn conforms(heap: &Heap, unit: Option<Value>, plan: &Plan, v: Value, n: usize, checked: &mut fixpt_hash::HashSet<(u64, usize)>) -> bool {
    let mut stack = vec![(v, n)];
    while let Some((v, n)) = stack.pop() {
        if !checked.insert((v.raw(), n)) {
            continue;
        }
        let ok = match &plan.nodes[n] {
            Node::Atoms(ks) => ks.iter().any(|k| admits(heap, unit, *k, v)),
            Node::Str => heap.obj_type(v) == Some(ObjType::String),
            Node::Utf8 => heap.is_utf8(v),
            Node::Bytes => heap.obj_type(v) == Some(ObjType::Bytevector),
            Node::Pair(_, _) if v == Value::NULL => true,
            Node::Pair(a, d) => {
                v.is_pair() && {
                    stack.push((heap.car(v), *a));
                    stack.push((heap.cdr(v), *d));
                    true
                }
            }
            Node::Product(fs) => {
                v.is_bloblet() && heap.bloblet_kind(v) == PRODUCT_KIND && heap.bloblet_len(v) == fs.len() && {
                    stack.extend(fs.iter().enumerate().map(|(i, f)| (heap.bloblet_value(v, i), *f)));
                    true
                }
            }
            Node::Sum(arms) => {
                v.is_bloblet()
                    && heap.bloblet_kind(v) == SUM_KIND
                    && arms.iter().find(|a| a.tag == heap.bloblet_value(v, 0)).is_some_and(|a| {
                        stack.push((heap.bloblet_value(v, 1), a.node));
                        true
                    })
            }
        };
        if !ok {
            return false;
        }
    }
    true
}
