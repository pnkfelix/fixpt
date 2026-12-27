//! FX-26's `display` and `write` (`TODO.md` §357): a value printed as its
//! description says, a constant the checker derived from the value's type
//! where the call is checked (`fixpt_fx26::shown`, which says how it is
//! written). The evaluator written in FX-26 prints alike (`eval-show.fx`).
//!
//! What is printed depends on the value and on the labels its type gives,
//! never on a binder's name. Reader data is written whole, as `write` or
//! `display` writes it (`print.rs`); a product `(product (#:x 1) …)`, or
//! `(tuple 1 …)` where its labels are `1` to `n`; a sum `(sum #:tag v)`;
//! a list as a list; a box `#<ref v>`; an array `#(v …)`; what is shown by
//! name alone, `#<name>`; reader data of a union (`(14)`) walked, a pair as
//! a list and a vector by its elements. Mutable data may hold a cycle: past `FUEL`
//! values the rest is `…`.

use crate::print::{display_value, write_value_fx26};
use fixpt_heap::{Heap, ObjType, Value};

/// How many values a print walks, at most.
pub const FUEL: i64 = 10000;

/// `v` as description `d` prints it, by `write` if `write`, else `display`.
pub fn shown(heap: &Heap, d: Value, v: Value, write: bool) -> String {
    let mut p = Printer { heap, write, fuel: FUEL, names: Vec::new(), out: String::new() };
    p.put(d, v);
    p.out
}

struct Printer<'h> {
    heap: &'h Heap,
    write: bool,
    fuel: i64,
    /// The descriptions named `(9 n d)` in force, innermost last.
    names: Vec<(i64, Value)>,
    out: String,
}

impl Printer<'_> {
    fn nth(&self, mut l: Value, i: usize) -> Value {
        for _ in 0..i {
            l = self.heap.cdr(l);
        }
        self.heap.car(l)
    }

    fn items(&self, mut l: Value) -> Vec<Value> {
        let mut out = Vec::new();
        while l.is_pair() {
            out.push(self.heap.car(l));
            l = self.heap.cdr(l);
        }
        out
    }

    /// Of `r`, a description looked through, what a list's next element and
    /// rest are: a pair's parts, or reader data's own (`(14)`).
    fn pair_parts(&self, r: Value) -> Option<(Value, Value)> {
        if !r.is_pair() {
            return None;
        }
        match self.heap.car(r).as_fixnum() {
            7 => Some((self.nth(r, 1), self.nth(r, 2))),
            14 => Some((r, r)),
            _ => None,
        }
    }

    fn name(&self, sym: Value) -> String {
        fixpt_read::shown_name(&self.heap.symbol_name(sym)).to_string()
    }

    /// `d` with each `(10 n)` and `(9 n d)` looked through, the names in
    /// force kept.
    fn unnamed(&mut self, mut d: Value) -> Value {
        loop {
            if !d.is_pair() {
                return d;
            }
            match self.heap.car(d).as_fixnum() {
                9 => {
                    let n = self.nth(d, 1).as_fixnum();
                    let e = self.nth(d, 2);
                    self.names.push((n, e));
                    d = e;
                }
                10 => {
                    let n = self.nth(d, 1).as_fixnum();
                    d = self.names.iter().rev().find(|(m, _)| *m == n).map(|(_, e)| *e).expect("a description names what it uses");
                }
                _ => return d,
            }
        }
    }

    fn put(&mut self, d: Value, v: Value) {
        if self.fuel <= 0 {
            self.out.push('…');
            return;
        }
        self.fuel -= 1;
        let depth = self.names.len();
        let d = self.unnamed(d);
        self.put_unnamed(d, v);
        self.names.truncate(depth);
    }

    fn put_unnamed(&mut self, d: Value, v: Value) {
        if !d.is_pair() {
            let s = if self.write { write_value_fx26(self.heap, v) } else { display_value(self.heap, v) };
            self.out.push_str(&s);
            return;
        }
        let code = self.heap.car(d).as_fixnum();
        if code == 2 {
            let s = format!("#<{}>", self.name(self.nth(d, 1)));
            self.out.push_str(&s);
            return;
        }
        // A rep named (`rep-named`, `TODO.md` §359): `#<name …>`, its
        // name a string, around what its own description prints.
        if code == 15 {
            let s = self.heap.string_to_rust(self.nth(d, 1));
            self.out.push_str(&format!("#<{s} "));
            self.put(self.nth(d, 2), v);
            self.out.push('>');
            return;
        }
        // `nil`, where a type has it beside a compound.
        if v.is_null() {
            self.out.push_str("()");
            return;
        }
        match code {
            5 => {
                let fields = self.items(self.heap.cdr(d));
                let labels: Vec<String> = fields.iter().map(|f| self.name(self.heap.car(*f))).collect();
                let tuple = labels.iter().enumerate().all(|(i, l)| *l == (i + 1).to_string());
                self.out.push_str(if tuple { "(tuple" } else { "(product" });
                for (i, (f, l)) in fields.iter().zip(&labels).enumerate() {
                    let x = self.heap.bloblet_value(v, i);
                    let e = self.nth(*f, 1);
                    if tuple {
                        self.out.push(' ');
                        self.put(e, x);
                    } else {
                        self.out.push_str(&format!(" (#:{l} "));
                        self.put(e, x);
                        self.out.push(')');
                    }
                }
                self.out.push(')');
            }
            6 => {
                let tag = self.heap.sum_tag(v);
                let x = self.heap.sum_payload(v);
                let arm = self.items(self.heap.cdr(d)).into_iter().find(|a| self.heap.car(*a) == tag);
                self.out.push_str(&format!("(sum #:{} ", self.name(tag)));
                match arm {
                    Some(a) => self.put(self.nth(a, 1), x),
                    None => self.out.push_str("#<?>"),
                }
                self.out.push(')');
            }
            // Reader data: a pair as a list (below), a vector by its
            // elements, an atom whole.
            14 if !v.is_pair() => {
                if self.heap.is_a(v, ObjType::Vector) {
                    self.out.push_str("#(");
                    for i in 0..self.heap.obj_len(v) {
                        if i > 0 {
                            self.out.push(' ');
                        }
                        self.put(d, self.heap.obj_ref(v, i));
                    }
                    self.out.push(')');
                } else {
                    let s = if self.write { write_value_fx26(self.heap, v) } else { display_value(self.heap, v) };
                    self.out.push_str(&s);
                }
            }
            7 | 14 => {
                let (a, rest) = self.pair_parts(d).expect("a pair's description");
                self.out.push('(');
                self.put(a, self.heap.car(v));
                let mut v = self.heap.cdr(v);
                let mut rest = rest;
                loop {
                    if v.is_null() {
                        break;
                    }
                    // Out of fuel: a cycle, or a long list; the rest `…`.
                    if self.fuel <= 0 {
                        self.out.push_str(" …");
                        break;
                    }
                    let depth = self.names.len();
                    let r = self.unnamed(rest);
                    let parts = self.pair_parts(r).filter(|_| v.is_pair());
                    let Some((e, next)) = parts else {
                        self.out.push_str(" . ");
                        self.put_unnamed_fueled(r, v);
                        self.names.truncate(depth);
                        break;
                    };
                    self.out.push(' ');
                    self.put(e, self.heap.car(v));
                    rest = next;
                    v = self.heap.cdr(v);
                    self.names.truncate(depth);
                }
                self.out.push(')');
            }
            11 => {
                self.out.push_str("#<ref ");
                let x = if self.heap.is_a(v, ObjType::Box) { self.heap.unbox(v) } else { self.heap.bloblet_value(v, 0) };
                self.put(self.nth(d, 1), x);
                self.out.push('>');
            }
            12 => {
                self.out.push_str("#(");
                let e = self.nth(d, 1);
                for i in 0..self.heap.bloblet_len(v) {
                    if i > 0 {
                        self.out.push(' ');
                    }
                    self.put(e, self.heap.bloblet_value(v, i));
                }
                self.out.push(')');
            }
            _ => self.out.push_str("#<?>"),
        }
    }

    /// `put`, of a description already looked through.
    fn put_unnamed_fueled(&mut self, d: Value, v: Value) {
        if self.fuel <= 0 {
            self.out.push('…');
            return;
        }
        self.fuel -= 1;
        self.put_unnamed(d, v);
    }
}
