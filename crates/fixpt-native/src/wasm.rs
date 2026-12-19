//! Cellular words compiled to WebAssembly (`docs/web.md`): Stage B for the
//! machine a web page runs, where nothing can be written into memory and
//! jumped to, but a new module can be made and instantiated at any time.
//!
//! The Rust cellular machine (`fixpt_engine::cellular`) asks this compiler,
//! through its `CellJit` hook, to run the word it is in. A word entered
//! often enough becomes one WebAssembly function, which runs the cells it
//! can on that machine's own stacks and returns before the first cell it
//! leaves to the machine: an allocation past the heap's inline limit (where
//! a safepoint would collect), control, a runtime primitive, a
//! call of anything but a cellular closure, a return through a prompt or a
//! mark, and the slow way of any cell (a bignum, a type that is wrong, an
//! overflow, a field it cannot check from a trailer). A cell it leaves has
//! not run, so the machine runs it as it would have, and traps as it would
//! have. The machine stays the oracle; this only skips its dispatch where a
//! cell's fast way is plain.
//!
//! A call or a return it runs does the machine's stack work, then goes on
//! in the code of the word it went to, by a tail call through the table
//! (`go`, which the host gives each module), so WebAssembly's stack does
//! not grow. It finds that code by the word's
//! address in a table this compiler keeps in memory (`Cache::links`). A
//! word not there has the machine ask for its code.
//!
//! **The code holds no address.** A word's operands that are references
//! (a `lit` of an object, a global's cell) are read from the word as it
//! runs, as the native machines read them (`cellular.rs`), so a collection
//! may move the word. What the code depends on is the word's *shape*: its
//! routines and the operands that are not references. Code is kept by
//! shape, and words of the same shape share it. A word is found by its
//! address while the heap's `move_count` stands still, and by its shape
//! again after.
//!
//! The function's body is the usual way to have any cell be an entry in a
//! structured language: one block per instruction, nested, and a
//! `br_table` on `k` into them, inside a loop that a branch goes round.
//!
//! On wasm32, with the `wasm-jit` feature, the page's JavaScript compiles
//! each module and puts its function in this module's table
//! (`web/fixpt-core.js`, `jit_install`); the machine calls it through a
//! function pointer. Elsewhere, [`compile`] works (and is tested) and
//! nothing runs.

use fixpt_engine::cellular::{
    CALLOUT_PURE, CALLOUT_ROUTINE, CALLOUT_STORE, CellJit, DS_LIMIT, Found, JIT_CALLOUT, JIT_GROW, JIT_MISSED, JIT_POLL,
    JitFrame, MARK_MARK, PROMPT_MARK, RS_LIMIT,
};
use fixpt_hash::HashMap;
use fixpt_heap::layout::cellular::{
    CLOSURE_FREE0, CLOSURE_WORD, GLOBAL_VALUE, PRIMITIVES, ROUTINES, WORD_CELL0, WORD_ENTRY, WORD_TWIN,
    operands, routine,
};
use fixpt_heap::heap::REGION_SLOTS;
use fixpt_heap::layout::{H_FIELDS, H_FIELDS_FROZEN, H_KIND, H_LARGE, H_SUFFIX_FROZEN, KIND_EXTENSION, T_DISTANCE, kind};
use fixpt_heap::value::make_header;
use fixpt_heap::value::{TAG_BLOBLET, TAG_HEADER, TAG_PAIR, TAG_SUFFIX_REF, TAG_TRAILER};
use fixpt_heap::{Heap, Value};
use std::cell::RefCell;

mod regcode;

/// In a shape, where a cell is a reference: no cell is this.
const REF: u64 = u64::MAX;
/// A register word's shape begins with this, which no cell is.
const REGISTER: u64 = u64::MAX - 1;

/// A word's shape: its cells, from `WORD_CELL0`, each reference as `REF`.
pub fn shape(heap: &Heap, w: Value) -> Vec<u64> {
    heap.bloblet_fields_from(w, WORD_CELL0)
        .into_iter()
        .map(|c| if c.is_ref() { REF } else { c.raw() })
        .collect()
}

/// Word `w`, its name and cells, for a trace.
pub fn describe(heap: &Heap, w: Value) -> String {
    let name = heap.bloblet_slot(w, fixpt_heap::layout::cellular::WORD_NAME);
    let name = if heap.obj_type(name) == Some(fixpt_heap::ObjType::Symbol) {
        heap.symbol_name(name)
    } else {
        "?".into()
    };
    let mut out = format!("{name}:");
    let twin = heap.bloblet_slot(w, WORD_TWIN);
    let w = if !heap.is_register_word(w) && heap.is_register_word(twin) { twin } else { w };
    let cells = heap.bloblet_fields_from(w, WORD_CELL0);
    if heap.is_register_word(w) {
        // Register code: each instruction and its operands.
        out.push_str(" (register code)");
        let mut i = 0;
        while let Some(op) = cells.get(i).filter(|c| c.is_fixnum()).and_then(|c| fixpt_heap::layout::regcode::OPS.get(c.as_fixnum() as usize)) {
            out.push(' ');
            out.push_str(op.0);
            for x in cells.iter().skip(i + 1).take(op.1) {
                out.push_str(&if x.is_fixnum() { format!(" {}", x.as_fixnum()) } else { " <ref>".to_string() });
            }
            out.push(';');
            i += 1 + op.1;
        }
        return out;
    }
    let mut i = 0;
    while i < cells.len() {
        let c = cells[i];
        let n = if c.is_fixnum() && c.as_fixnum() > 0 && (c.as_fixnum() as usize) < PRIMITIVES {
            c.as_fixnum() as usize
        } else {
            0
        };
        if n == 0 {
            out.push_str(" <word>");
            i += 1;
            continue;
        }
        let r = ROUTINES[n].0;
        out.push(' ');
        out.push_str(r);
        for j in 1..=operands(r) {
            let x = cells.get(i + j).copied().unwrap_or(Value::FALSE);
            if x.is_fixnum() {
                out.push_str(&format!(" {}", x.as_fixnum()));
            } else {
                out.push_str(" <ref>");
            }
        }
        out.push(';');
        i += 1 + operands(r);
    }
    out
}

// ------------------------------------------------------------ the encoder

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

fn sleb(out: &mut Vec<u8>, mut n: i64) {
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

// The function's locals: its parameter, the frame, then these.
const ST: u32 = 0;
const SP: u32 = 1;
const BASE: u32 = 2;
const LIM: u32 = 3;
const W: u32 = 4;
const FPA: u32 = 5;
const K: u32 = 6;
const T: u32 = 7;
const FUEL: u32 = 8;
const STEPS: u32 = 9;
const CLO: u32 = 10;
const A: u32 = 11;
const B: u32 = 12;
const R: u32 = 13;
/// Whether the code left by a call or a return, to go on in the word it
/// went to; and a scratch address.
const X: u32 = 14;
const U: u32 = 15;

// `JitFrame`'s fields, by offset.
const F_WORD: u64 = 0;
const F_DS: u64 = 8;
const F_LEN: u64 = 16;
const F_LIMIT: u64 = 24;
const F_FP: u64 = 32;
const F_K: u64 = 40;
const F_FUEL: u64 = 48;
const F_STEPS: u64 = 56;
const F_CLO: u64 = 64;
const F_RS: u64 = 72;
const F_RS_LEN: u64 = 80;
const F_RS_LIMIT: u64 = 88;
const F_RS_BASE: u64 = 96;
const F_LINKS: u64 = 104;
const F_WHY: u64 = 112;
const F_TOP: u64 = 120;
const F_ALLOC_LIMIT: u64 = 128;
const F_WORDS: u64 = 136;
const F_REGIONS: u64 = 144;
const F_GENS: u64 = 152;
const F_AUX: u64 = 160;
const _: () = {
    assert!(std::mem::offset_of!(JitFrame, regions) == F_REGIONS as usize);
    assert!(std::mem::offset_of!(JitFrame, gens) == F_GENS as usize);
    assert!(std::mem::offset_of!(JitFrame, aux) == F_AUX as usize);
    assert!(std::mem::offset_of!(JitFrame, top) == F_TOP as usize);
    assert!(std::mem::offset_of!(JitFrame, alloc_limit) == F_ALLOC_LIMIT as usize);
    assert!(std::mem::offset_of!(JitFrame, words) == F_WORDS as usize);
    assert!(std::mem::offset_of!(JitFrame, rs) == F_RS as usize);
    assert!(std::mem::offset_of!(JitFrame, rs_len) == F_RS_LEN as usize);
    assert!(std::mem::offset_of!(JitFrame, rs_limit) == F_RS_LIMIT as usize);
    assert!(std::mem::offset_of!(JitFrame, rs_base) == F_RS_BASE as usize);
    assert!(std::mem::offset_of!(JitFrame, links) == F_LINKS as usize);
    assert!(std::mem::offset_of!(JitFrame, why) == F_WHY as usize);
    assert!(std::mem::offset_of!(JitFrame, word) == F_WORD as usize);
    assert!(std::mem::offset_of!(JitFrame, ds) == F_DS as usize);
    assert!(std::mem::offset_of!(JitFrame, len) == F_LEN as usize);
    assert!(std::mem::offset_of!(JitFrame, limit) == F_LIMIT as usize);
    assert!(std::mem::offset_of!(JitFrame, fp) == F_FP as usize);
    assert!(std::mem::offset_of!(JitFrame, k) == F_K as usize);
    assert!(std::mem::offset_of!(JitFrame, fuel) == F_FUEL as usize);
    assert!(std::mem::offset_of!(JitFrame, steps) == F_STEPS as usize);
    assert!(std::mem::offset_of!(JitFrame, clo) == F_CLO as usize);
};

/// A function body being written, and how deep its blocks are, so that a
/// branch names a block by the depth it was opened at.
struct Body {
    code: Vec<u8>,
    depth: u32,
    /// The depth of the outermost block, whose end is the exit.
    out: u32,
    /// The loop's depth, which a branch in the word goes round.
    top: u32,
    /// Where a failed check goes instead of leaving (`exit_if`): register
    /// code's slow path, which the machine cannot take over.
    fail: Option<u32>,
}

impl Body {
    fn op(&mut self, b: u8) -> &mut Self {
        self.code.push(b);
        self
    }
    fn get(&mut self, l: u32) -> &mut Self {
        self.op(0x20);
        uleb(&mut self.code, l as u64);
        self
    }
    fn set(&mut self, l: u32) -> &mut Self {
        self.op(0x21);
        uleb(&mut self.code, l as u64);
        self
    }
    fn tee(&mut self, l: u32) -> &mut Self {
        self.op(0x22);
        uleb(&mut self.code, l as u64);
        self
    }
    fn i32c(&mut self, n: i64) -> &mut Self {
        self.op(0x41);
        sleb(&mut self.code, n as i32 as i64);
        self
    }
    fn i64c(&mut self, n: i64) -> &mut Self {
        self.op(0x42);
        sleb(&mut self.code, n);
        self
    }
    /// `i64.load` at the address on the stack plus `off`.
    fn load(&mut self, off: u64) -> &mut Self {
        self.op(0x29).op(3);
        uleb(&mut self.code, off);
        self
    }
    /// `i64.store` of (address, value) at the address plus `off`.
    fn store(&mut self, off: u64) -> &mut Self {
        self.op(0x37).op(3);
        uleb(&mut self.code, off);
        self
    }
    fn block(&mut self, kind: u8) -> u32 {
        self.op(kind).op(0x40);
        self.depth += 1;
        self.depth - 1
    }
    fn end(&mut self) -> &mut Self {
        self.depth -= 1;
        self.op(0x0b)
    }
    fn rel(&self, label: u32) -> u64 {
        (self.depth - 1 - label) as u64
    }
    fn br(&mut self, label: u32) -> &mut Self {
        let r = self.rel(label);
        self.op(0x0c);
        uleb(&mut self.code, r);
        self
    }
    /// Leave, cell `k` not run, if the i32 on the stack is not zero.
    fn exit_if(&mut self, k: usize) -> &mut Self {
        if let Some(l) = self.fail {
            self.block_if();
            self.br(l);
            return self.end();
        }
        self.block_if();
        self.i32c(k as i64).set(K);
        let out = self.out;
        self.br(out);
        self.end()
    }
    fn block_if(&mut self) {
        self.block(0x04);
    }
    /// The machine's state from the frame into locals.
    fn prologue(&mut self) {
        self.get(ST).load(F_DS).op(0xa7).set(BASE);
        self.get(BASE)
            .get(ST)
            .load(F_LEN)
            .op(0xa7)
            .i32c(3)
            .op(0x74)
            .op(0x6a)
            .set(SP);
        self.get(BASE)
            .get(ST)
            .load(F_LIMIT)
            .op(0xa7)
            .i32c(3)
            .op(0x74)
            .op(0x6a)
            .set(LIM);
        self.get(BASE)
            .get(ST)
            .load(F_FP)
            .op(0xa7)
            .i32c(3)
            .op(0x74)
            .op(0x6a)
            .set(FPA);
        self.get(ST)
            .load(F_WORD)
            .op(0xa7)
            .i32c(TAG_BLOBLET as i64)
            .op(0x6b)
            .set(W);
        self.get(ST).load(F_K).op(0xa7).set(K);
        self.get(ST).load(F_FUEL).set(FUEL);
        self.get(ST).load(F_STEPS).set(STEPS);
        self.get(ST).load(F_CLO).set(CLO);
    }
    /// The state back to the frame; then on to another word's code if the
    /// code went to one (`X`), by its links, else back to the machine.
    fn epilogue(&mut self) {
        // Back to the frame.
        self.get(ST)
            .get(SP)
            .get(BASE)
            .op(0x6b)
            .i32c(3)
            .op(0x76)
            .op(0xad)
            .store(F_LEN);
        self.get(ST).get(K).op(0xad).store(F_K);
        self.get(ST).get(FUEL).store(F_FUEL);
        self.get(ST).get(STEPS).store(F_STEPS);
        self.get(ST)
            .get(W)
            .op(0xad)
            .i64c(TAG_BLOBLET as i64)
            .op(0x7c)
            .store(F_WORD);
        self.get(ST)
            .get(FPA)
            .get(BASE)
            .op(0x6b)
            .i32c(3)
            .op(0x76)
            .op(0xad)
            .store(F_FP);
        self.get(ST).get(CLO).store(F_CLO);
        // Gone to another word: on in its code, found by its address in the
        // links (`Cache::links`), with WebAssembly's stack no deeper; else back
        // to the machine, to ask for it.
        self.get(X);
        self.block_if();
        self.get(W).op(0xad).i64c(TAG_BLOBLET as i64).op(0x7c).set(A);
        self.get(ST)
            .load(F_LINKS)
            .op(0xa7)
            .get(A)
            .i64c(3)
            .op(0x88)
            .get(A)
            .i64c(15)
            .op(0x88)
            .op(0x85)
            .op(0xa7)
            .i32c(LINKS as i64 - 1)
            .op(0x71)
            .i32c(4)
            .op(0x74)
            .op(0x6a)
            .set(U);
        self.get(U).load(0).get(A).op(0x51);
        self.block_if();
        // return_call of the host's `go` (function 0), which tail-calls the
        // function at that index in the table.
        self.get(ST).get(U).load(8).op(0xa7).op(0x12).op(0);
        self.end();
        self.get(ST).i64c(JIT_MISSED as i64).store(F_WHY);
        self.end();
    }
    /// Primitive `name` of `INLINE_PRIMS` on the values on top, its value
    /// in their place: its common case, else leave, at cell `k`, nothing
    /// changed. The values are there, and the heap not at its limit
    /// (`safepoint`).
    fn inline_prim(&mut self, name: &str, n: i64, k: usize) {
        let (f, t) = (Value::FALSE.raw() as i64, Value::TRUE.raw() as i64);
        match name {
            "%region-cons" => {
                // A pair in the region whose handle is third from
                // the top, in its current chunk, if it has room.
                // Else the machine's: a handle that is no region's,
                // a region with no chunk or a full one, which may
                // give the heap.
                // The handle, a fixnum h < REGION_SLOTS: 8h, its raw bits.
                self.at(3).load(0).set(A);
                self.get(A).i64c(7).op(0x83).op(0x50).op(0x45).exit_if(k);
                self.get(A)
                    .i64c(8 * REGION_SLOTS as i64)
                    .op(0x5a)
                    .exit_if(k);
                // Its entry, [fill, end], two `usize`s: on wasm32, 8 bytes,
                // at 8h.
                self.get(ST)
                    .load(F_REGIONS)
                    .op(0xa7)
                    .get(A)
                    .op(0xa7)
                    .op(0x6a)
                    .set(U);
                self.get(U).op(0x28).op(2).op(0).set(T);
                self.get(T)
                    .i32c(2)
                    .op(0x6a)
                    .get(U)
                    .op(0x28)
                    .op(2)
                    .op(4)
                    .op(0x4b)
                    .exit_if(k);
                self.get(U).get(T).i32c(2).op(0x6a).op(0x36).op(2).op(0);
                self.get(ST)
                    .load(F_WORDS)
                    .op(0xa7)
                    .get(T)
                    .i32c(3)
                    .op(0x74)
                    .op(0x6a)
                    .set(T);
                self.get(T).at(2).load(0).store(0);
                self.get(T).at(1).load(0).store(8);
                self.at(3)
                    .get(T)
                    .op(0xad)
                    .i64c(TAG_PAIR as i64)
                    .op(0x7c)
                    .store(0)
                    .sp_by(-2);
            }
            "char-whitespace?" => {
                // Of an ASCII character: tab to carriage return, or
                // a space.
                self.at(1).load(0).set(A);
                self.char_in(A, k);
                self.get(A).i64c(8).op(0x88).set(B);
                self.get(B).i64c(128).op(0x5a).exit_if(k);
                self.at(1)
                    .i64c(t)
                    .i64c(f)
                    .get(B)
                    .i64c(9)
                    .op(0x7d)
                    .i64c(5)
                    .op(0x54)
                    .get(B)
                    .i64c(32)
                    .op(0x51)
                    .op(0x72)
                    .op(0x1b)
                    .store(0);
            }
            "%fx26-char-in?" => {
                // Whether the string on top holds the character
                // under it: its length, then its characters, 32
                // bits each, after its header.
                self.at(2).load(0).set(A);
                self.char_in(A, k);
                self.get(A).i64c(8).op(0x88).set(A);
                self.at(1).load(0).set(B);
                self.header(B, k);
                self.kind_is(kind("string")).op(0x45).exit_if(k);
                self.get(T)
                    .i32c(16)
                    .op(0x6a)
                    .get(T)
                    .load(8)
                    .op(0xa7)
                    .i32c(2)
                    .op(0x74)
                    .op(0x6a)
                    .set(U);
                self.get(T).i32c(16).op(0x6a).set(T);
                self.i64c(f).set(B);
                let done = self.block(0x02);
                let again = self.block(0x03);
                self.get(T).get(U).op(0x4f);
                self.block_if();
                self.br(done);
                self.end();
                self.get(T).op(0x35).op(2).op(0).get(A).op(0x51);
                self.block_if();
                self.i64c(t).set(B).br(done);
                self.end();
                self.get(T).i32c(4).op(0x6a).set(T);
                self.br(again);
                self.end();
                self.end();
                self.at(2).get(B).store(0).sp_by(-1);
            }
            "%bloblet-fields" => {
                self.at(1).load(0).set(A);
                self.header(A, k);
                self.get(R)
                    .i64c(1 << H_LARGE.lo)
                    .op(0x83)
                    .i64c(0)
                    .op(0x52)
                    .exit_if(k);
                self.at(1)
                    .get(R)
                    .i64c(H_FIELDS.lo as i64)
                    .op(0x88)
                    .i64c(H_FIELDS.mask() as i64)
                    .op(0x83)
                    .i64c(3)
                    .op(0x86)
                    .store(0);
            }
            "%bloblet-set!" => {
                // Of a bloblet the program made: `(obj k x)`.
                self.at(2).load(0).set(A);
                self.at(3).load(0).set(B);
                self.set_field(1, Some(kind("bloblet")), k);
                self.at(3)
                    .i64c(Value::UNSPECIFIED.raw() as i64)
                    .store(0)
                    .sp_by(-2);
            }
            "string-length" | "string-ref" => {
                let at = if name == "string-ref" { 2 } else { 1 };
                self.at(at).load(0).set(A);
                self.header(A, k);
                self.kind_is(kind("string")).op(0x45).exit_if(k);
                if name == "string-length" {
                    self.at(1).get(T).load(8).i64c(3).op(0x86).store(0);
                } else {
                    // An index, a fixnum short of the length.
                    self.at(1).load(0).set(B);
                    self.get(B).i64c(7).op(0x83).i64c(0).op(0x52).exit_if(k);
                    self.get(B).i64c(3).op(0x88).set(B);
                    self.get(B).get(T).load(8).op(0x5a).exit_if(k);
                    self.at(2)
                        .get(T)
                        .get(B)
                        .op(0xa7)
                        .i32c(2)
                        .op(0x74)
                        .op(0x6a)
                        .op(0x35)
                        .op(2)
                        .op(16)
                        .i64c(8)
                        .op(0x86)
                        .i64c(CHAR0 as i64)
                        .op(0x7c)
                        .store(0)
                        .sp_by(-1);
                }
            }
            "symbol?" => {
                self.at(1).load(0).set(A);
                self.i64c(f).set(B);
                let done = self.block(0x02);
                self.get(A).i64c(7).op(0x83).i64c(TAG_BLOBLET as i64).op(0x52);
                self.block_if();
                self.br(done);
                self.end();
                self.header(A, k);
                self.i64c(t).i64c(f).kind_is(kind("symbol")).op(0x1b).set(B);
                self.end();
                self.at(1).get(B).store(0);
            }
            "%symbol-hash" => {
                // Its first value after its name.
                self.at(1).load(0).set(A);
                self.header(A, k);
                self.kind_is(kind("symbol")).op(0x45).exit_if(k);
                self.at(1).get(T).load(16).store(0);
            }
            "%fx26-bitwise-and" => {
                self.at(2).load(0).set(A).at(1).load(0).set(B);
                self.get(A)
                    .get(B)
                    .op(0x84)
                    .i64c(7)
                    .op(0x83)
                    .op(0x50)
                    .op(0x45)
                    .exit_if(k);
                self.at(2).get(A).get(B).op(0x83).store(0).sp_by(-1);
            }
            "%make-frozen" => {
                // A sum or a product: the first value its kind, a fixnum,
                // whose bits are the header's kind as they are; the rest
                // its fields, frozen, after its trailer.
                let total = n as usize;
                self.at(n as u64).load(0).set(A);
                self.get(A).i64c(7).op(0x83).i64c(0).op(0x52).exit_if(k);
                self.get(A).i64c(0x7f8).op(0x5a).exit_if(k);
                self.bump(total + 1, k);
                let h = make_header(0, total, 0);
                let h = H_FIELDS_FROZEN.put(h, 1);
                let h = H_SUFFIX_FROZEN.put(h, 1);
                self.get(T).i64c(h as i64).get(A).op(0x7c).store(0);
                let trailer = T_DISTANCE.put(TAG_TRAILER, total as u64);
                self.get(T).i64c(trailer as i64).store(8 * total as u64);
                // Field j at the suffix less 8j; value j - 2 of n - 1, at
                // n - j + 1 from the top.
                for j in 2..=total {
                    self.get(T).at((n as usize - j + 1) as u64).load(0).store(8 * (total + 1 - j) as u64);
                }
                self.sp_by(-(n - 1));
                self.at(1)
                    .get(T)
                    .op(0xad)
                    .i64c(8 * (total as i64 + 1) + TAG_BLOBLET as i64)
                    .op(0x7c)
                    .store(0);
            }
            "string=?" => {
                // Of two strings: their lengths, then their characters, 32
                // bits each. The first's header's address kept in `A`.
                self.at(2).load(0).set(B);
                self.header(B, k);
                self.kind_is(kind("string")).op(0x45).exit_if(k);
                self.get(T).op(0xad).set(A);
                self.at(1).load(0).set(B);
                self.header(B, k);
                self.kind_is(kind("string")).op(0x45).exit_if(k);
                // The length in R, then 4 × the characters left in U.
                self.get(T).load(8).tee(R).get(A).op(0xa7).load(8).op(0x52);
                self.block_if();
                self.at(2).i64c(f).store(0);
                self.end();
                self.get(T).load(8).get(A).op(0xa7).load(8).op(0x51);
                self.block_if();
                self.i64c(t).set(B);
                self.get(R).op(0xa7).i32c(2).op(0x74).set(U);
                let done = self.block(0x02);
                let again = self.block(0x03);
                self.get(U).op(0x45);
                self.op(0x0d);
                let r = self.rel(done);
                uleb(&mut self.code, r);
                self.get(U).i32c(4).op(0x6b).set(U);
                self.get(T).get(U).op(0x6a).op(0x28).op(2).op(16);
                self.get(A).op(0xa7).get(U).op(0x6a).op(0x28).op(2).op(16);
                self.op(0x47);
                self.block_if();
                self.i64c(f).set(B);
                self.br(done);
                self.end();
                self.br(again);
                self.end();
                self.end();
                self.at(2).get(B).store(0);
                self.end();
                self.sp_by(-1);
            }
            "char-numeric?" => {
                // Of an ASCII character: `0` to `9`.
                self.at(1).load(0).set(A);
                self.char_in(A, k);
                self.get(A).i64c(8).op(0x88).set(B);
                self.get(B).i64c(128).op(0x5a).exit_if(k);
                self.at(1)
                    .i64c(t)
                    .i64c(f)
                    .get(B)
                    .i64c('0' as i64)
                    .op(0x7d)
                    .i64c(9)
                    .op(0x58)
                    .op(0x1b)
                    .store(0);
            }
            "pair?" => {
                self.at(1)
                    .i64c(t)
                    .i64c(f)
                    .at(1)
                    .load(0)
                    .i64c(7)
                    .op(0x83)
                    .i64c(TAG_PAIR as i64)
                    .op(0x51)
                    .op(0x1b)
                    .store(0);
            }
            "modulo" | "%fx26-mul" => {
                fixnums_on_top(self, k);
                if name == "modulo" {
                    // The remainder, with the divisor's sign (Scheme's);
                    // by zero, the machine's to report.
                    self.get(B).op(0x50).exit_if(k);
                    self.get(A).get(B).op(0x81).set(R);
                    self.get(R).i64c(0).op(0x52).get(R).get(B).op(0x85).i64c(0).op(0x53).op(0x71);
                    self.block_if();
                    self.get(R).get(B).op(0x7c).set(R);
                    self.end();
                } else {
                    // A product in 61 bits: of factors under 2^31 each
                    // (the first as its bits, the second as its value).
                    self.get(B).i64c(3).op(0x87).set(B);
                    for l in [A, B] {
                        self.get(l).i64c(1 << 31).op(0x7c).i64c(1 << 32).op(0x5a).exit_if(k);
                    }
                    self.get(A).get(B).op(0x7e).set(R);
                }
                self.at(2).get(R).store(0).sp_by(-1);
            }
            _ => unreachable!("{name} is not compiled"),
        }
    }
    /// `cons` of the two on top (the car under the cdr), where the heap has
    /// room; else leave, at cell `k`.
    fn cons_top(&mut self, k: usize) {
        // A pair of the two on top, the car under the cdr, where
        // the heap has room; else the machine's, which may collect.
        self.need(2, k).bump(2, k);
        self.get(T).at(2).load(0).store(0);
        self.get(T).at(1).load(0).store(8);
        self.at(2)
            .get(T)
            .op(0xad)
            .i64c(TAG_PAIR as i64)
            .op(0x7c)
            .store(0)
            .sp_by(-1);
    }
    /// `field@` of the two on top, `(obj k)`; else leave, at cell `k`.
    fn field_at_top(&mut self, k: usize) {
        // `(obj k)`: field k of a bloblet with a trailer.
        self.need(2, k);
        self.at(1).load(0).set(A).at(2).load(0).set(B);
        self.get(A).i64c(7).op(0x83).i64c(0).op(0x52).exit_if(k);
        self.trailer_field(B, None, k);
        self.at(2).get(T).load(0).store(0).sp_by(-1);
    }
    /// A cellular closure of the word in cell `k + 1` over the `c` values
    /// on top, in their place; else leave, at cell `k`.
    fn closure_top(&mut self, k: usize, c: i64) {
        // A cellular closure of the word in the next cell over the
        // `c` values on top, as `make_bloblet` lays one out: its
        // header, its fields (the free values, then the word), its
        // trailer, and no suffix.
        let total = c as usize + 2;
        self.get(SP)
            .get(FPA)
            .op(0x6b)
            .i32c(8 * c)
            .op(0x48)
            .exit_if(k);
        if c == 0 {
            self.room(k);
        }
        self.bump(total + 1, k);
        let header = make_header(kind("cellular-closure"), total, 0);
        self.get(T).i64c(header as i64).store(0);
        let trailer = T_DISTANCE.put(TAG_TRAILER, total as u64);
        self.get(T).i64c(trailer as i64).store(8 * total as u64);
        // Field j is at the suffix less 8j: the suffix is 8(total + 1)
        // past the header.
        let field = |j: usize| 8 * (total + 1 - j) as u64;
        self.get(T).operand(k).store(field(CLOSURE_WORD));
        for i in 0..c {
            self.get(T)
                .at((c - i) as u64)
                .load(0)
                .store(field(CLOSURE_FREE0 + i as usize));
        }
        self.sp_by(-c);
        self.get(SP)
            .get(T)
            .op(0xad)
            .i64c(8 * (total as i64 + 1) + TAG_BLOBLET as i64)
            .op(0x7c)
            .store(0)
            .sp_by(1);
    }
    /// Leave unless the data stack holds `n` values.
    fn need(&mut self, n: u64, k: usize) -> &mut Self {
        // sp - base < 8n
        self.get(SP)
            .get(BASE)
            .op(0x6b)
            .i32c(8 * n as i64)
            .op(0x49)
            .exit_if(k)
    }
    /// Leave unless the heap has room for `n` words short of its inline
    /// limit (`JitFrame::alloc_limit`); else take them, the first's address
    /// in `T`. The heap's top is a `usize`, which on wasm32, where the code
    /// runs, is 32 bits.
    fn bump(&mut self, n: usize, k: usize) -> &mut Self {
        self.get(ST).load(F_TOP).op(0xa7).set(U);
        self.get(U).op(0x28).op(2).op(0).set(T);
        self.get(T)
            .i32c(n as i64)
            .op(0x6a)
            .get(ST)
            .load(F_ALLOC_LIMIT)
            .op(0xa7)
            .op(0x4b)
            .exit_if(k);
        self.get(U).get(T).i32c(n as i64).op(0x6a).op(0x36).op(2).op(0);
        self.get(ST)
            .load(F_WORDS)
            .op(0xa7)
            .get(T)
            .i32c(3)
            .op(0x74)
            .op(0x6a)
            .set(T)
    }
    /// Cell `k` run: a unit of fuel spent and a step counted.
    fn spend(&mut self) -> &mut Self {
        self.get(FUEL).i64c(1).op(0x7d).set(FUEL);
        self.get(STEPS).i64c(1).op(0x7c).set(STEPS)
    }
    /// Leave, cell `k` not run, unless the machine's limits allow a call
    /// from a data stack `less` values lower than now (`check_limits`); and,
    /// if it `pushes`, unless there is room for a return entry.
    fn limits(&mut self, less: i64, pushes: bool, k: usize) -> &mut Self {
        self.get(SP)
            .get(BASE)
            .op(0x6b)
            .i32c(3)
            .op(0x76)
            .i32c(less)
            .op(0x6b)
            .i32c(DS_LIMIT as i64)
            .op(0x4b)
            .exit_if(k);
        self.get(ST)
            .load(F_RS_LEN)
            .i64c(2)
            .op(0x88)
            .i64c(RS_LIMIT as i64)
            .op(0x5a)
            .exit_if(k);
        if pushes {
            self.get(ST)
                .load(F_RS_LEN)
                .i64c(4)
                .op(0x7c)
                .get(ST)
                .load(F_RS_LIMIT)
                .op(0x56)
                .exit_if(k);
        }
        self
    }
    /// A return entry pushed, as the machine's `push_return`: this word,
    /// the cell `back` to return to, the frame and the closure.
    fn push_return(&mut self, back: usize) -> &mut Self {
        self.get(ST)
            .load(F_RS)
            .op(0xa7)
            .get(ST)
            .load(F_RS_LEN)
            .op(0xa7)
            .i32c(3)
            .op(0x74)
            .op(0x6a)
            .set(U);
        self.get(U)
            .get(W)
            .op(0xad)
            .i64c(TAG_BLOBLET as i64)
            .op(0x7c)
            .store(0);
        self.get(U).i64c(Value::fixnum(back as i64).raw() as i64).store(8);
        // A frame pointer as a fixnum is its offset in bytes.
        self.get(U).get(FPA).get(BASE).op(0x6b).op(0xad).store(16);
        self.get(U).get(CLO).store(24);
        self.get(ST)
            .get(ST)
            .load(F_RS_LEN)
            .i64c(4)
            .op(0x7c)
            .store(F_RS_LEN)
    }
    /// Go on in the word whose value is in `l`, at its first cell: leave,
    /// for the exit to go there.
    fn go(&mut self, l: u32) -> &mut Self {
        self.get(l)
            .op(0xa7)
            .i32c(TAG_BLOBLET as i64)
            .op(0x6b)
            .set(W);
        self.i32c(WORD_CELL0 as i64).set(K);
        self.i32c(1).set(X);
        let out = self.out;
        self.br(out)
    }
    /// Leave unless there is room for one more value.
    fn room(&mut self, k: usize) -> &mut Self {
        self.get(SP).get(LIM).op(0x4f).exit_if(k)
    }
    /// The address of the value `n` from the top (1 is the top).
    fn at(&mut self, n: u64) -> &mut Self {
        self.get(SP).i32c(8 * n as i64).op(0x6b)
    }
    fn sp_by(&mut self, n: i64) -> &mut Self {
        self.get(SP).i32c(8 * n).op(0x6a).set(SP)
    }
    /// Cell `k`'s operand, as the word holds it now: field `k + 1`.
    fn operand(&mut self, k: usize) -> &mut Self {
        self.get(W).i32c(8 * (k as i64 + 1)).op(0x6b).load(0)
    }
    /// Leave unless the i64 in `l` is a bloblet with a trailer that says it
    /// has field `f`, whose address is then in `T`. `f` is `None` when it is
    /// in `A`, as `8f`.
    fn trailer_field(&mut self, l: u32, f: Option<usize>, k: usize) -> &mut Self {
        // A bloblet: its suffix, as an address, in T.
        self.get(l)
            .i64c(7)
            .op(0x83)
            .i64c(TAG_BLOBLET as i64)
            .op(0x52)
            .exit_if(k);
        self.get(l)
            .op(0xa7)
            .i32c(TAG_BLOBLET as i64)
            .op(0x6b)
            .set(T);
        // The word before its suffix is a trailer, in R.
        self.get(T)
            .i32c(8)
            .op(0x6b)
            .load(0)
            .tee(R)
            .i64c(7)
            .op(0x83)
            .i64c(TAG_TRAILER as i64)
            .op(0x52)
            .exit_if(k);
        // 2 ≤ f ≤ F, where 8F is the trailer less its tag.
        match f {
            Some(f) => {
                assert!(f >= 2);
                self.i64c(8 * f as i64).set(A);
            }
            None => {
                self.get(A).i64c(16).op(0x53).exit_if(k);
            }
        }
        self.get(A)
            .get(R)
            .i64c(TAG_TRAILER as i64)
            .op(0x7d)
            .op(0x56)
            .exit_if(k);
        // The field's address.
        self.get(T).get(A).op(0xa7).op(0x6b).set(T)
    }

    /// Leave where the machine's `prim`, a safepoint, would collect: the
    /// heap's top at its inline limit, as `cons` leaves.
    fn safepoint(&mut self, k: usize) -> &mut Self {
        self.get(ST)
            .load(F_TOP)
            .op(0xa7)
            .op(0x28)
            .op(2)
            .op(0)
            .get(ST)
            .load(F_ALLOC_LIMIT)
            .op(0xa7)
            .op(0x4f)
            .exit_if(k)
    }
    /// Leave unless the i64 in `l` is a bloblet whose main header is found
    /// as the heap finds it in the common case: just before its suffix, or
    /// where a trailer there says. Its suffix's address then in `U`, its
    /// header's in `T`, and the header in `R`.
    fn header(&mut self, l: u32, k: usize) -> &mut Self {
        self.get(l)
            .i64c(7)
            .op(0x83)
            .i64c(TAG_BLOBLET as i64)
            .op(0x52)
            .exit_if(k);
        self.get(l).op(0xa7).i32c(TAG_BLOBLET as i64).op(0x6b).set(U);
        self.get(U).i32c(8).op(0x6b).load(0).set(R);
        // A header or a trailer there: its tag less a trailer's, 0 or 1.
        self.get(R)
            .i64c(7)
            .op(0x83)
            .i64c(TAG_TRAILER as i64)
            .op(0x7d)
            .i64c(1)
            .op(0x56)
            .exit_if(k);
        // The header: there, or a trailer's distance further back.
        self.get(U)
            .i32c(8)
            .op(0x6b)
            .get(R)
            .op(0xa7)
            .i32c(TAG_TRAILER as i64)
            .op(0x6b)
            .i32c(0)
            .get(R)
            .i64c(7)
            .op(0x83)
            .i64c(TAG_TRAILER as i64)
            .op(0x51)
            .op(0x1b)
            .op(0x6b)
            .set(T);
        self.get(T).load(0).set(R);
        // A main header, not an extension.
        self.get(R)
            .i64c(7)
            .op(0x83)
            .i64c(TAG_HEADER as i64)
            .op(0x52)
            .exit_if(k);
        self.kind_is(KIND_EXTENSION).exit_if(k)
    }
    /// Whether the header in `R` is of kind `c`, an i32.
    fn kind_is(&mut self, c: u8) -> &mut Self {
        self.get(R)
            .i64c(H_KIND.lo as i64)
            .op(0x88)
            .i64c(H_KIND.mask() as i64)
            .op(0x83)
            .i64c(c as i64)
            .op(0x51)
    }
    /// Leave unless the i64 in `l` is a character.
    fn char_in(&mut self, l: u32, k: usize) -> &mut Self {
        self.get(l)
            .i64c(0xff)
            .op(0x83)
            .i64c((CHAR0 & 0xff) as i64)
            .op(0x52)
            .exit_if(k)
    }
    /// Field `A` (a fixnum's raw bits) of the bloblet in `B` set to the
    /// value `x` from the top, as `Heap::set_bloblet_field` sets it, of a
    /// bloblet of kind `plain` if given; else leave. The write barrier's
    /// test made here: a store of what is not a reference, or into the
    /// nursery, needs nothing more; anything else is left to the machine.
    fn set_field(&mut self, x: u64, plain: Option<u8>, k: usize) -> &mut Self {
        self.get(A).i64c(7).op(0x83).i64c(0).op(0x52).exit_if(k);
        self.trailer_field(B, None, k);
        // The header, the trailer's distance back from the suffix: its
        // fields not frozen.
        self.get(B)
            .op(0xa7)
            .i32c(TAG_BLOBLET as i64 + 8)
            .op(0x6b)
            .get(R)
            .op(0xa7)
            .i32c(TAG_TRAILER as i64)
            .op(0x6b)
            .op(0x6b)
            .load(0)
            .set(R);
        self.get(R)
            .i64c(1 << H_FIELDS_FROZEN.lo)
            .op(0x83)
            .i64c(0)
            .op(0x52)
            .exit_if(k);
        if let Some(c) = plain {
            self.kind_is(c).op(0x45).exit_if(k);
        }
        // A value: not a trailer, a header or a forwarding pointer.
        self.at(x).load(0).set(A);
        self.get(A)
            .i64c(7)
            .op(0x83)
            .i64c(TAG_TRAILER as i64)
            .op(0x5a)
            .exit_if(k);
        self.barrier(A, T).exit_if(k);
        self.get(T).get(A).store(0)
    }
    /// Whether a store of the i64 in `v` at the address in `a` needs the
    /// write barrier's slow way, an i32: a reference (a pair, a suffix ref
    /// or a bloblet) stored outside the nursery.
    fn barrier(&mut self, v: u32, a: u32) -> &mut Self {
        let refs = (1 << TAG_PAIR) | (1 << TAG_SUFFIX_REF) | (1 << TAG_BLOBLET);
        self.i64c(refs)
            .get(v)
            .i64c(7)
            .op(0x83)
            .op(0x88)
            .op(0xa7)
            .i32c(1)
            .op(0x71)
            .get(ST)
            .load(F_GENS)
            .op(0xa7)
            .get(a)
            .i32c(Heap::GEN_TABLE_SHIFT as i64)
            .op(0x76)
            .op(0x6a)
            .op(0x2d)
            .op(0)
            .op(0)
            .i32c(0x7f)
            .op(0x71)
            .op(0x71)
    }
}

/// The two values on top, the deeper in `A` and the other in `B`, both
/// fixnums; else leave, at cell `k`.
fn fixnums_on_top(b: &mut Body, k: usize) {
    b.at(2).load(0).set(A).at(1).load(0).set(B);
    b.get(A).get(B).op(0x84).i64c(7).op(0x83).op(0x50).op(0x45).exit_if(k);
}

/// A character's raw bits, less its code point's (`c << 8`).
const CHAR0: u64 = Value::char('\0').raw();

fn fixnum(c: u64) -> Option<i64> {
    let v = Value::from_raw(c);
    v.is_fixnum().then(|| v.as_fixnum())
}

/// The routines the code runs.
const COMPILED: [&str; 35] = [
    "lit", "branch", "0branch", "dup", "drop", "swap", "over", "+", "-", "<", "eq", "car", "cdr",
    "pair-car", "pair-cdr", "slot", "slot!", "free", "global", "field", "field@", "field!",
    "int-add", "int-sub", "int-less", "int-eq", "call", "tailcall", "tcall", "ttailcall", "return",
    "exit", "cons", "closure", "prim",
];

/// The runtime's primitives the code runs (`prim`), each of the number of
/// values it takes (0: from 1 to `MAX_FREE`): `%region-cons` (`rcons`),
/// and those the front end calls most, as the machine runs it
/// (`WasmJit::stops`). Of each, the common case; anything else is left to
/// the machine.
const INLINE_PRIMS: [(&str, i64); 16] = [
    ("%region-cons", 3),
    ("char-whitespace?", 1),
    ("%fx26-char-in?", 2),
    ("%bloblet-fields", 1),
    ("%bloblet-set!", 3),
    ("string-length", 1),
    ("string-ref", 2),
    ("symbol?", 1),
    ("%symbol-hash", 1),
    ("%fx26-bitwise-and", 2),
    ("%make-frozen", 0),
    ("string=?", 2),
    ("char-numeric?", 1),
    ("pair?", 1),
    ("modulo", 2),
    ("%fx26-mul", 2),
];

/// The name of primitive `p`, if the code runs it of `count` values.
fn compiled_prim(p: i64, count: i64) -> Option<&'static str> {
    let name = fixpt_runtime::PRIMITIVES.get(usize::try_from(p).ok()?)?.name;
    INLINE_PRIMS
        .iter()
        .find(|&&(n, c)| n == name && (c == count || c == 0 && (1..=MAX_FREE).contains(&count)))
        .map(|&(n, _)| n)
}

/// The most free values of a closure compiled.
const MAX_FREE: i64 = 16;

/// The most values a tail call compiled slides down.
const MAX_TAIL_ARGS: i64 = 16;

/// Whether the routine of cell `c` goes to another word (or the same one
/// again): a call, a return, or a word's cell, which enters it.
fn transfers(c: u64) -> bool {
    match fixnum(c) {
        Some(n) => ["call", "tailcall", "tcall", "ttailcall", "return", "exit"]
            .iter()
            .any(|r| n == routine(r) as i64),
        None => true,
    }
}

/// Where each instruction of shape `cells` starts: its routine's cell, by k.
fn starts(cells: &[u64]) -> Vec<usize> {
    let mut starts = Vec::new();
    let mut i = 0;
    while i < cells.len() {
        starts.push(i + WORD_CELL0);
        let n = match fixnum(cells[i]) {
            Some(n) if n > 0 && (n as usize) < PRIMITIVES => operands(ROUTINES[n as usize].0),
            _ => 0,
        };
        i += 1 + n;
    }
    starts
}

/// Whether the code runs the instruction at `k`: its routine is one, and
/// a `field` is of a field a trailer can say is there.
fn does(cells: &[u64], k: usize) -> bool {
    // A word's cell: entering it.
    if cells[k - WORD_CELL0] == REF {
        return true;
    }
    let Some(n) = fixnum(cells[k - WORD_CELL0]).filter(|&n| n > 0 && (n as usize) < PRIMITIVES)
    else {
        return false;
    };
    let name = ROUTINES[n as usize].0;
    COMPILED.contains(&name)
        && (name != "field"
            || cells
                .get(k + 1 - WORD_CELL0)
                .and_then(|&c| fixnum(c))
                .is_some_and(|i| i >= 2))
        && (name != "prim"
            || matches!(
                (cells.get(k + 1 - WORD_CELL0).and_then(|&c| fixnum(c)), cells.get(k + 2 - WORD_CELL0).and_then(|&c| fixnum(c))),
                (Some(p), Some(n)) if compiled_prim(p, n).is_some()
            ))
        && (name != "closure"
            || cells
                .get(k + 2 - WORD_CELL0)
                .and_then(|&c| fixnum(c))
                .is_some_and(|n| (0..=MAX_FREE).contains(&n)))
        && (!name.ends_with("call")
            || cells
                .get(k + 1 - WORD_CELL0)
                .and_then(|&c| fixnum(c))
                .is_some_and(|n| (0..=MAX_TAIL_ARGS).contains(&n)))
}

/// By `k - WORD_CELL0`, whether to run the code of shape `cells` from that
/// cell: whether it runs at least `MIN_RUN` cells from there before it
/// leaves one to the machine, or reaches a branch, a call or a return,
/// which go on in compiled code if there is some. Entering the code costs
/// about what interpreting a few cells does, so a shorter stretch, as in a
/// small procedure between its calls, is left to the machine.
fn runs(cells: &[u64]) -> Vec<bool> {
    let starts = starts(cells);
    let mut runs = vec![false; cells.len()];
    // From the last instruction back: how far each runs straight on.
    let mut ahead = 0;
    for &k in starts.iter().rev() {
        let branch = fixnum(cells[k - WORD_CELL0])
            .is_some_and(|n| n == routine("branch") as i64 || n == routine("0branch") as i64)
            || transfers(cells[k - WORD_CELL0]);
        ahead = if !does(cells, k) {
            0
        } else if branch {
            MIN_RUN
        } else {
            ahead + 1
        };
        runs[k - WORD_CELL0] = ahead >= MIN_RUN;
    }
    runs
}

/// The fewest cells a run of compiled code should be worth (`runs`).
const MIN_RUN: usize = 4;

/// The most cells a word compiled may have.
pub const MAX_CELLS: usize = 4096;

/// The function for a word of shape `cells`: `(func (param i32))`, run on a
/// `JitFrame`. `None` when no cell of it is one this compiles, so that the
/// word is not worth a module.
pub fn function(cells: &[u64]) -> Option<Vec<u8>> {
    // A word this long is a table, not a loop; and its function would be
    // past what a browser compiles.
    if cells.len() > MAX_CELLS {
        return None;
    }
    let fix = |c: u64| {
        Value::from_raw(c)
            .is_fixnum()
            .then(|| Value::from_raw(c).as_fixnum())
    };
    let starts = starts(cells);
    let does = |k: usize| does(cells, k);
    if !starts.iter().any(|&k| does(k)) {
        return None;
    }
    let operand = |k: usize| cells.get(k + 1 - WORD_CELL0).copied();
    let (f, t) = (Value::FALSE.raw() as i64, Value::TRUE.raw() as i64);

    let mut b = Body {
        code: Vec::new(),
        depth: 0,
        out: 0,
        top: 0,
        fail: None,
    };
    b.prologue();

    b.out = b.block(0x02);
    b.top = b.block(0x03);
    let m = starts.len();
    let blocks: Vec<u32> = (0..m).map(|_| b.block(0x02)).collect();
    // The dispatch, on k: each instruction's block, else the exit.
    let (lo, hi) = (WORD_CELL0, WORD_CELL0 + cells.len());
    b.get(K).i32c(lo as i64).op(0x6b);
    b.op(0x0e);
    uleb(&mut b.code, (hi - lo) as u64);
    let mut j = 0;
    for k in lo..hi {
        let target = if starts.get(j) == Some(&k) {
            j += 1;
            blocks[m - j]
        } else {
            b.out
        };
        let rel = b.rel(target);
        uleb(&mut b.code, rel);
    }
    let rel = b.rel(b.out);
    uleb(&mut b.code, rel);

    for &k in &starts {
        // The code of instruction j follows the end of its block, which is
        // the innermost still open.
        b.end();
        if !does(k) {
            b.i32c(k as i64).set(K);
            let out = b.out;
            b.br(out);
            continue;
        }
        // Fuel, as the machine spends it: none left, it leaves.
        b.get(FUEL).op(0x50).exit_if(k);
        if cells[k - WORD_CELL0] == REF {
            // A word's cell: the word entered, as the machine's `enter`, if
            // it runs cells (its entry `docol`, or a native machine's code).
            b.get(W).i32c(8 * k as i64).op(0x6b).load(0).set(B);
            b.get(B)
                .i64c(7)
                .op(0x83)
                .i64c(TAG_BLOBLET as i64)
                .op(0x52)
                .exit_if(k);
            b.get(B)
                .op(0xa7)
                .i32c(TAG_BLOBLET as i64 + 8 * WORD_ENTRY as i64)
                .op(0x6b)
                .load(0)
                .tee(A)
                .op(0x50)
                .get(A)
                .i64c(7)
                .op(0x83)
                .i64c(TAG_BLOBLET as i64)
                .op(0x51)
                .op(0x72)
                .op(0x45)
                .exit_if(k);
            b.limits(0, true, k);
            b.push_return(k + 1);
            b.spend();
            b.go(B);
            continue;
        }
        let name = ROUTINES[fix(cells[k - WORD_CELL0]).expect("a routine") as usize].0;
        // Each instruction's checks come before it changes anything.
        match name {
            "lit" => {
                b.room(k);
                let x = operand(k).expect("lit's operand");
                b.get(SP);
                if x == REF {
                    b.operand(k);
                } else {
                    b.i64c(x as i64);
                }
                b.store(0).sp_by(1);
            }
            "dup" => {
                b.need(1, k).room(k);
                b.get(SP).at(1).load(0).store(0).sp_by(1);
            }
            "drop" => {
                b.need(1, k).sp_by(-1);
            }
            "swap" => {
                b.need(2, k);
                b.at(1).load(0).set(A);
                b.at(1).at(2).load(0).store(0);
                b.at(2).get(A).store(0);
            }
            "over" => {
                b.need(2, k).room(k);
                b.get(SP).at(2).load(0).store(0).sp_by(1);
            }
            "eq" => {
                b.need(2, k);
                b.at(2)
                    .i64c(t)
                    .i64c(f)
                    .at(2)
                    .load(0)
                    .at(1)
                    .load(0)
                    .op(0x51)
                    .op(0x1b)
                    .store(0)
                    .sp_by(-1);
            }
            "+" | "-" | "int-add" | "int-sub" => {
                b.need(2, k);
                b.at(2).load(0).set(A).at(1).load(0).set(B);
                // Both fixnums, else the machine's way.
                b.get(A)
                    .get(B)
                    .op(0x84)
                    .i64c(7)
                    .op(0x83)
                    .op(0x50)
                    .op(0x45)
                    .exit_if(k);
                let add = matches!(name, "+" | "int-add");
                b.get(A).get(B).op(if add { 0x7c } else { 0x7d }).set(R);
                // Overflow, as of the fixnums' 61 bits: of their shifted words.
                if add {
                    b.get(A).get(R).op(0x85).get(B).get(R).op(0x85).op(0x83);
                } else {
                    b.get(A).get(B).op(0x85).get(A).get(R).op(0x85).op(0x83);
                }
                b.i64c(0).op(0x53).exit_if(k);
                b.at(2).get(R).store(0).sp_by(-1);
            }
            "<" | "int-less" | "int-eq" => {
                b.need(2, k);
                b.at(2).load(0).set(A).at(1).load(0).set(B);
                b.get(A)
                    .get(B)
                    .op(0x84)
                    .i64c(7)
                    .op(0x83)
                    .op(0x50)
                    .op(0x45)
                    .exit_if(k);
                b.at(2)
                    .i64c(t)
                    .i64c(f)
                    .get(A)
                    .get(B)
                    .op(if name == "int-eq" { 0x51 } else { 0x53 })
                    .op(0x1b)
                    .store(0)
                    .sp_by(-1);
            }
            "0branch" | "branch" => {
                let off = fix(operand(k).expect("a branch's offset")).expect("a fixnum offset");
                let to = (k as i64 + 2 + off) as usize;
                let zero = name == "0branch";
                // The height a taken branch leaves, checked as the machine
                // checks it: past the limit, the machine runs the branch,
                // and traps.
                let too_high = |b: &mut Body| {
                    b.get(SP).get(BASE).op(0x6b).i32c(3).op(0x76);
                    if zero {
                        b.i32c(1).op(0x6b);
                    }
                    b.i32c(DS_LIMIT as i64).op(0x4b).exit_if(k);
                };
                if zero {
                    b.need(1, k);
                    // Whether the flag is #f, so the branch is taken, in T.
                    b.at(1).load(0).i64c(f).op(0x51).set(T);
                    b.get(T);
                    b.block_if();
                    too_high(&mut b);
                    b.end();
                } else {
                    too_high(&mut b);
                }
                b.get(FUEL).i64c(1).op(0x7d).set(FUEL);
                b.get(STEPS).i64c(1).op(0x7c).set(STEPS);
                let top = b.top;
                if zero {
                    b.sp_by(-1);
                    b.get(T);
                    b.block_if();
                    b.i32c(to as i64).set(K);
                    b.br(top);
                    b.end();
                } else {
                    b.i32c(to as i64).set(K);
                    b.br(top);
                }
                continue;
            }
            "car" | "cdr" | "pair-car" | "pair-cdr" => {
                b.need(1, k);
                b.at(1)
                    .load(0)
                    .tee(A)
                    .i64c(7)
                    .op(0x83)
                    .i64c(TAG_PAIR as i64)
                    .op(0x52)
                    .exit_if(k);
                let off = if name.ends_with("car") { 0 } else { 8 };
                b.at(1)
                    .get(A)
                    .op(0xa7)
                    .i32c(TAG_PAIR as i64)
                    .op(0x6b)
                    .load(off)
                    .store(0);
            }
            "slot" | "slot!" => {
                let i = fix(operand(k).expect("a slot's number")).expect("a fixnum slot");
                // Slot i must be on the stack: below the top, for `slot!`,
                // which pops first.
                b.get(FPA).i32c(8 * i).op(0x6a).set(T);
                if name == "slot" {
                    b.room(k);
                    b.get(T).get(SP).op(0x4f).exit_if(k);
                    b.get(SP).get(T).load(0).store(0).sp_by(1);
                } else {
                    b.need(1, k);
                    b.get(T).at(1).op(0x4f).exit_if(k);
                    b.get(T).at(1).load(0).store(0).sp_by(-1);
                }
            }
            "free" => {
                let i = fix(operand(k).expect("a free value's number")).expect("a fixnum");
                b.room(k);
                b.trailer_field(CLO, Some(CLOSURE_FREE0 + i as usize), k);
                b.get(SP).get(T).load(0).store(0).sp_by(1);
            }
            "field" => {
                let i = fix(operand(k).expect("a field's number")).expect("a fixnum");
                if i < 2 {
                    b.i32c(k as i64).set(K);
                    let out = b.out;
                    b.br(out);
                    continue;
                }
                b.need(1, k);
                b.at(1).load(0).set(B);
                b.trailer_field(B, Some(i as usize), k);
                b.at(1).get(T).load(0).store(0);
            }
            "global" => {
                b.room(k);
                b.get(SP)
                    .operand(k)
                    .op(0xa7)
                    .i32c(TAG_BLOBLET as i64 + 8 * GLOBAL_VALUE as i64)
                    .op(0x6b)
                    .load(0)
                    .store(0)
                    .sp_by(1);
            }
            "cons" => {
                b.cons_top(k);
            }
            "prim" => {
                // The machine's `prim` is a safepoint first: so the code
                // leaves where that would collect, the heap's top at its
                // limit, as for `cons`.
                let p = fix(operand(k).expect("a primitive's number")).expect("a fixnum");
                let n = fix(cells[k + 2 - WORD_CELL0]).expect("a count");
                let name = compiled_prim(p, n).expect("a primitive compiled");
                b.need(n as u64, k).safepoint(k);
                b.inline_prim(name, n, k);
            }
            "field@" => {
                b.field_at_top(k);
            }
            "field!" => {
                // `(x obj k)`: field k of a bloblet with a trailer set to x.
                b.need(3, k);
                b.at(1).load(0).set(A).at(2).load(0).set(B);
                b.set_field(3, None, k);
                b.sp_by(-3);
            }
            "closure" => {
                let c = fix(cells[k + 2 - WORD_CELL0]).expect("a closure's count");
                b.closure_top(k, c);
            }
            "call" | "tailcall" | "tcall" | "ttailcall" => {
                let n = fix(operand(k).expect("a call's count")).expect("a fixnum count");
                // The callee and its n values above the frame.
                b.get(SP)
                    .get(FPA)
                    .op(0x6b)
                    .i32c(8 * (n + 1))
                    .op(0x48)
                    .exit_if(k);
                // A cellular closure, by its header's kind, which its
                // trailer says where to find. Anything else is the
                // machine's: an adapter, a native closure, a continuation.
                b.at(1).load(0).set(A);
                b.get(A)
                    .i64c(7)
                    .op(0x83)
                    .i64c(TAG_BLOBLET as i64)
                    .op(0x52)
                    .exit_if(k);
                b.get(A)
                    .op(0xa7)
                    .i32c(TAG_BLOBLET as i64)
                    .op(0x6b)
                    .set(T);
                b.get(T)
                    .i32c(8)
                    .op(0x6b)
                    .load(0)
                    .tee(R)
                    .i64c(7)
                    .op(0x83)
                    .i64c(TAG_TRAILER as i64)
                    .op(0x52)
                    .exit_if(k);
                // The header: the trailer's distance back from it.
                b.get(T)
                    .i32c(8 - TAG_TRAILER as i64)
                    .op(0x6b)
                    .get(R)
                    .op(0xa7)
                    .op(0x6b)
                    .load(0)
                    .i64c(3)
                    .op(0x88)
                    .i64c(0xff)
                    .op(0x83)
                    .i64c(kind("cellular-closure") as i64)
                    .op(0x52)
                    .exit_if(k);
                let tail = name.ends_with("tailcall");
                b.limits(1, !tail, k);
                // Its word, in B; the callee popped.
                b.get(T)
                    .i32c(8 * CLOSURE_WORD as i64)
                    .op(0x6b)
                    .load(0)
                    .set(B);
                b.sp_by(-1);
                if tail {
                    // The values slid down over this frame.
                    for i in 0..n {
                        b.get(FPA)
                            .get(SP)
                            .i32c(8 * (n - i))
                            .op(0x6b)
                            .load(0)
                            .store(8 * i as u64);
                    }
                    b.get(FPA).i32c(8 * n).op(0x6a).set(SP);
                } else {
                    b.push_return(k + 2);
                    b.get(SP).i32c(8 * n).op(0x6b).set(FPA);
                }
                b.get(A).set(CLO);
                b.spend();
                b.go(B);
                continue;
            }
            "return" | "exit" => {
                let ret = name == "return";
                if ret {
                    // The value, and the frame under it.
                    b.need(1, k);
                    b.get(SP).i32c(8).op(0x6b).get(FPA).op(0x49).exit_if(k);
                }
                // A return to below the run's base, or through a prompt or
                // a mark, is the machine's.
                b.get(ST)
                    .load(F_RS_LEN)
                    .get(ST)
                    .load(F_RS_BASE)
                    .op(0x58)
                    .exit_if(k);
                b.get(ST)
                    .load(F_RS)
                    .op(0xa7)
                    .get(ST)
                    .load(F_RS_LEN)
                    .op(0xa7)
                    .i32c(3)
                    .op(0x74)
                    .op(0x6a)
                    .i32c(32)
                    .op(0x6b)
                    .set(U);
                b.get(U).load(0).tee(B).i64c(PROMPT_MARK.raw() as i64).op(0x51);
                b.get(B).i64c(MARK_MARK.raw() as i64).op(0x51).op(0x72).exit_if(k);
                if ret {
                    b.get(FPA).at(1).load(0).store(0);
                    b.get(FPA).i32c(8).op(0x6a).set(SP);
                }
                b.get(U).load(8).op(0xa7).i32c(3).op(0x76).set(K);
                b.get(BASE).get(U).load(16).op(0xa7).op(0x6a).set(FPA);
                b.get(U).load(24).set(CLO);
                b.get(ST)
                    .get(ST)
                    .load(F_RS_LEN)
                    .i64c(4)
                    .op(0x7d)
                    .store(F_RS_LEN);
                b.spend();
                b.get(B)
                    .op(0xa7)
                    .i32c(TAG_BLOBLET as i64)
                    .op(0x6b)
                    .set(W);
                b.i32c(1).set(X);
                let out = b.out;
                b.br(out);
                continue;
            }
            _ => unreachable!("{name} is compiled"),
        }
        b.get(FUEL).i64c(1).op(0x7d).set(FUEL);
        b.get(STEPS).i64c(1).op(0x7c).set(STEPS);
    }
    // Past the last instruction: where the machine would be.
    b.i32c(hi as i64).set(K);
    b.end(); // the loop
    b.end(); // the exit
    b.epilogue();
    b.op(0x0b);
    assert_eq!(b.depth, 0);
    Some(b.code)
}

/// A module of one function, `run`, for a word of shape `cells`: it
/// imports the memory as `env.memory`.
pub fn compile(cells: &[u64]) -> Option<Vec<u8>> {
    Some(module(&function(cells)?, &LOCALS))
}

/// The locals after the parameter, as a function's code declares them: 7
/// i32s, 6 i64s, 2 i32s.
const LOCALS: [u8; 7] = [3, 7, 0x7f, 6, 0x7e, 2, 0x7f];

/// A module of one function, `run`, of body `body` and locals `locals`.
fn module(body: &[u8], locals: &[u8]) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    let section = |m: &mut Vec<u8>, id: u8, payload: &[u8]| {
        m.push(id);
        uleb(m, payload.len() as u64);
        m.extend_from_slice(payload);
    };
    // Types: (i32) -> (), and `go`'s, (i32, i32) -> ().
    section(&mut m, 1, &[2, 0x60, 1, 0x7f, 0, 0x60, 2, 0x7f, 0x7f, 0]);
    // Imports: env.memory, a memory of at least no pages; and fixpt.go,
    // `go(frame, f)`, which tail-calls function `f` of the table. The table
    // is not imported here: V8 makes each change to a table cost more for
    // each instance that imported it, live or not, so the host's one
    // instance of `go` imports it for all.
    let mut imp = vec![2];
    for (module, name, kind) in [("env", "memory", &[2, 0, 0][..]), ("fixpt", "go", &[0, 1])] {
        for s in [module, name] {
            uleb(&mut imp, s.len() as u64);
            imp.extend_from_slice(s.as_bytes());
        }
        imp.extend_from_slice(kind);
    }
    section(&mut m, 2, &imp);
    // Functions: one, of type 0.
    section(&mut m, 3, &[1, 0]);
    // Exports: `run`, function 1, after the import.
    section(&mut m, 7, &[1, 3, b'r', b'u', b'n', 0, 1]);
    // Code: the locals, then the body.
    let mut f = locals.to_vec();
    f.extend_from_slice(body);
    let mut code = vec![1];
    uleb(&mut code, f.len() as u64);
    code.extend_from_slice(&f);
    section(&mut m, 10, &code);
    m
}

// ----------------------------------------------------------- the machine's

/// Code for a shape: how often a word of it was entered without code, its
/// function once made (or `Failed`), and the sweep it was last asked for in.
#[derive(Default)]
struct Shape {
    key: Box<[u64]>,
    entries: u32,
    code: Code,
    /// By `k - WORD_CELL0`, whether the code runs that cell.
    runs: Vec<bool>,
    /// The bytes of its module, while it has one.
    bytes: u64,
    last: u64,
    /// Whether it is a register word's (its key begins `REGISTER`): code
    /// any point of which is run, by the word, or its twin at its entry.
    register: bool,
}

#[derive(Default, Clone, Copy, PartialEq, Debug)]
enum Code {
    #[default]
    None,
    Failed,
    Fn(usize),
}

/// Entries in [`Cache::recent`], and in [`Cache::links`], which the same
/// bits of a word's address index (code computes them too).
const RECENT: usize = 4096;
const LINKS: usize = RECENT;
const _: () = assert!(LINKS.is_power_of_two());

/// A sweep every this many collections (the heap's `move_count`), or
/// once this many shapes were new since the last: a program that
/// collects rarely still lets go of what it no longer runs, and of the
/// shapes it counted once and never again.
const SWEEP_EVERY: u64 = 16;
const SWEEP_SHAPES: usize = 4096;

/// A shape not asked for in this many sweeps is let go: its code, if any,
/// and what was counted of it.
const IDLE_SWEEPS: u64 = 2;

/// Code kept at most, in bytes of modules, by default
/// (`FIXPT_WASM_JIT_BYTES`): past it, the least recently used is let go.
pub const DEFAULT_MAX_BYTES: u64 = 16 << 20;

/// What the compiler keeps: the code, a cache. Anything in it may be let go
/// at any time the machine asks (never while code runs, as code calls
/// nothing that asks), and is made again if its words get hot again.
#[derive(Default)]
struct Cache {
    stamp: u64,
    /// The shape of a word, by its address, while the heap's `move_count`
    /// stands still: first in an array that a word's address bits index
    /// (each entry the word, then its shape's index plus one, 0 for none),
    /// which is asked on every call and return; then in a map.
    recent: Vec<(u64, u32)>,
    by_word: HashMap<u64, usize>,
    /// For code, which reads it: a word, then the function its code is,
    /// for each word found with code since the heap's `move_count` changed
    /// or code was let go. A word missing from it is asked for (`find`).
    links: Vec<[u64; 2]>,
    by_shape: HashMap<Box<[u64]>, usize>,
    shapes: Vec<Shape>,
    /// Sweeps made, and the `move_count` and the shapes there were after
    /// the last.
    sweeps: u64,
    swept_at: u64,
    shapes_at: usize,
    /// Bytes of the modules kept, and the most to keep.
    live: u64,
    max: u64,
    compiled: u64,
    evicted: u64,
    bytes: u64,
    /// Calls into compiled code, and the cells they ran.
    calls: u64,
    steps: u64,
}

impl Cache {
    /// Shape `i`'s code let go, if it has some.
    fn evict(&mut self, i: usize, host: &dyn Host) {
        let s = &mut self.shapes[i];
        if let Code::Fn(f) = s.code {
            host.uninstall(f);
            self.live -= s.bytes;
            self.evicted += 1;
        }
        (s.code, s.entries, s.bytes) = (Code::None, 0, 0);
        s.runs = Vec::new();
    }

    /// No code may go to a function let go: what `evict`s call last.
    fn forget_links(&mut self) {
        self.links.iter_mut().for_each(|l| *l = [0, 0]);
    }

    /// The shapes not asked for in `IDLE_SWEEPS` sweeps let go, and the
    /// rest renumbered: so the maps by word, which hold their numbers, are
    /// emptied too. Made when the heap's `move_count` has changed, which
    /// empties them anyway.
    fn sweep(&mut self, host: &dyn Host) {
        self.sweeps += 1;
        let keep_from = self.sweeps.saturating_sub(IDLE_SWEEPS);
        for i in 0..self.shapes.len() {
            if self.shapes[i].last < keep_from {
                self.evict(i, host);
            }
        }
        self.shapes.retain(|s| s.last >= keep_from);
        self.by_shape.clear();
        for (i, s) in self.shapes.iter().enumerate() {
            self.by_shape.insert(s.key.clone(), i);
        }
        self.by_word.clear();
        self.recent.iter_mut().for_each(|e| *e = (0, 0));
        self.forget_links();
        self.shapes_at = self.shapes.len();
    }

    /// Room for `bytes` more of code: the least recently used let go until
    /// there is, all but shape `keep`.
    fn make_room(&mut self, bytes: u64, keep: usize, host: &dyn Host) {
        if self.live + bytes <= self.max {
            return;
        }
        let mut order: Vec<usize> = (0..self.shapes.len()).filter(|&i| i != keep && matches!(self.shapes[i].code, Code::Fn(_))).collect();
        order.sort_by_key(|&i| self.shapes[i].last);
        for i in order {
            if self.live + bytes <= self.max {
                break;
            }
            self.evict(i, host);
        }
        self.forget_links();
    }
}

/// Where code is put to run: on wasm32 the page (`web/fixpt-core.js`);
/// elsewhere, and in tests, something else.
pub trait Host {
    /// The module's function installed, if it could be: a handle to it.
    fn install(&self, module: &[u8]) -> Option<usize>;
    /// The function `f` installed let go: its handle may be given again.
    fn uninstall(&self, f: usize);
    /// The function `f` run on `frame`.
    fn call(&self, f: usize, frame: &mut JitFrame);
}

/// The page's: the module's function table.
pub struct Table;

impl Host for Table {
    fn install(&self, module: &[u8]) -> Option<usize> {
        install(module)
    }
    fn uninstall(&self, f: usize) {
        uninstall(f)
    }
    fn call(&self, f: usize, frame: &mut JitFrame) {
        call(f, frame)
    }
}

/// The compiler the machine is given (`fixpt_engine::cellular::set_jit`):
/// a word is compiled the `threshold`th time it is entered.
pub struct WasmJit {
    threshold: u32,
    host: Box<dyn Host>,
    cache: RefCell<Cache>,
    /// With `FIXPT_WASM_JIT_STATS`: how often code stopped at each cell it
    /// left to the machine, by the cell and, for `prim`, its primitive.
    stops: Option<RefCell<HashMap<(u64, u64), u64>>>,
    /// Whether a cellular word whose twin is register code is entered by
    /// that code: unless `FIXPT_WASM_JIT_NO_REGISTER`, to compare.
    register: bool,
}

/// What a [`WasmJit`] has done.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Stats {
    /// Words compiled, all the bytes of their modules, and those kept now.
    pub compiled: u64,
    pub bytes: u64,
    pub live: u64,
    /// Functions let go, and sweeps made.
    pub evicted: u64,
    pub sweeps: u64,
    /// Calls into compiled code, and the cells they ran.
    pub calls: u64,
    pub steps: u64,
}

impl WasmJit {
    /// Code in the page's table, at most `max_bytes` of modules kept.
    pub fn new(threshold: u32, max_bytes: u64) -> WasmJit {
        WasmJit::with_host(threshold, max_bytes, Box::new(Table))
    }

    pub fn with_host(threshold: u32, max_bytes: u64, host: Box<dyn Host>) -> WasmJit {
        let cache = Cache { max: max_bytes, ..Cache::default() };
        let stops = std::env::var_os("FIXPT_WASM_JIT_STATS").map(|_| RefCell::default());
        let register = std::env::var_os("FIXPT_WASM_JIT_NO_REGISTER").is_none();
        WasmJit { threshold: threshold.max(1), host, cache: RefCell::new(cache), stops, register }
    }

    /// Where code stopped most, with `FIXPT_WASM_JIT_STATS`: the `n` cells
    /// it left to the machine most often, by name, and how often.
    pub fn stops(&self, n: usize) -> Vec<(String, u64)> {
        let Some(stops) = &self.stops else { return Vec::new() };
        let mut all: Vec<((u64, u64), u64)> = stops.borrow().iter().map(|(&k, &v)| (k, v)).collect();
        all.sort_by_key(|&(_, count)| std::cmp::Reverse(count));
        all.into_iter()
            .take(n)
            .map(|((cell, p), count)| {
                let v = Value::from_raw(cell);
                let prim = |p: u64| fixpt_runtime::PRIMITIVES.get(p as usize).map_or("?", |d| d.name);
                let name = match v.is_fixnum().then(|| v.as_fixnum()) {
                    None if cell == REF => match (p >> 56, p & 0xff) {
                        (JIT_POLL, _) => "(poll)".to_string(),
                        (JIT_GROW, _) => "(grow)".to_string(),
                        (_, CALLOUT_ROUTINE) if (p >> 8) & 0xff_ffff == routine("prim") => format!("(callout prim {})", prim(p >> 32)),
                        (_, CALLOUT_ROUTINE) => format!("(callout {})", ROUTINES.get(((p >> 8) & 0xff_ffff) as usize).map_or("?", |r| r.0)),
                        (_, CALLOUT_PURE) => format!("(pure {})", prim((p >> 8) as u32 as u64)),
                        (_, CALLOUT_STORE) => "(store)".to_string(),
                        _ => "(callout ?)".to_string(),
                    },
                    Some(r) if r > 0 && (r as usize) < PRIMITIVES => match ROUTINES[r as usize].0 {
                        "prim" => format!("prim {}", fixpt_runtime::PRIMITIVES.get(p as usize).map_or("?", |d| d.name)),
                        name => name.to_string(),
                    },
                    Some(_) => "?".to_string(),
                    None => "<word>".to_string(),
                };
                (name, count)
            })
            .collect()
    }

    pub fn stats(&self) -> Stats {
        let c = self.cache.borrow();
        Stats { compiled: c.compiled, bytes: c.bytes, live: c.live, evicted: c.evicted, sweeps: c.sweeps, calls: c.calls, steps: c.steps }
    }
}

/// Whether this build can run what [`compile`] makes.
pub const WASM_JIT_AVAILABLE: bool = cfg!(all(target_arch = "wasm32", feature = "wasm-jit"));

impl CellJit for WasmJit {
    fn find(&self, heap: &mut Heap, w: Value, k: usize) -> Found {
        let mut c = self.cache.borrow_mut();
        let c = &mut *c;
        if heap.move_count() != c.stamp || c.recent.is_empty() {
            c.by_word.clear();
            c.recent.clear();
            c.recent.resize(RECENT, (0, 0));
            c.links.clear();
            c.links.resize(LINKS, [0, 0]);
            c.stamp = heap.move_count();
            if c.stamp >= c.swept_at + SWEEP_EVERY {
                c.swept_at = c.stamp;
                c.sweep(&*self.host);
            }
        }
        if c.shapes.len() >= c.shapes_at + SWEEP_SHAPES {
            c.sweep(&*self.host);
        }
        let slot = ((w.raw() >> 3) ^ (w.raw() >> 15)) as usize % RECENT;
        let i = match c.recent[slot] {
            (word, i) if word == w.raw() && i > 0 => i as usize - 1,
            _ => match c.by_word.get(&w.raw()) {
                Some(&i) => {
                    c.recent[slot] = (w.raw(), i as u32 + 1);
                    i
                }
                None => {
                    // A register word's code, or, for a cellular word whose
                    // twin is register code compiled, that code, which it
                    // is entered by.
                    let register_shape = |rw: Value| {
                        let mut s = vec![REGISTER];
                        s.extend(shape(heap, rw));
                        s
                    };
                    let (s, register) = if heap.is_register_word(w) {
                        (register_shape(w), true)
                    } else {
                        if !heap.is_cellular_word(w) || !heap.word_runs_cells(w) {
                            return Found::Nothing;
                        }
                        let rw = heap.bloblet_slot(w, WORD_TWIN);
                        match (self.register && heap.is_register_word(rw)).then(|| register_shape(rw)).filter(|s| regcode::eligible(&s[1..])) {
                            Some(s) => (s, true),
                            None => (shape(heap, w), false),
                        }
                    };
                    let s = s.into_boxed_slice();
                    let n = c.shapes.len();
                    let i = match c.by_shape.get(&s) {
                        Some(&i) => i,
                        None => {
                            c.by_shape.insert(s.clone(), n);
                            c.shapes.push(Shape { key: s, register, ..Shape::default() });
                            n
                        }
                    };
                    c.by_word.insert(w.raw(), i);
                    c.recent[slot] = (w.raw(), i as u32 + 1);
                    i
                }
            },
        };
        c.shapes[i].last = c.sweeps;
        let code = match c.shapes[i].code {
            Code::Fn(f) => f,
            Code::Failed => return Found::Nothing,
            Code::None => {
                // A register word is run only by its code: made at once.
                let register = c.shapes[i].register;
                c.shapes[i].entries += 1;
                if c.shapes[i].entries < self.threshold && !(register && heap.is_register_word(w)) {
                    return Found::Nothing;
                }
                if std::env::var_os("FIXPT_WASM_JIT_TRACE").is_some() {
                    eprintln!("fixpt: compiling {}", describe(heap, w));
                }
                let cells = c.shapes[i].key.to_vec();
                let made = if register { regcode::compile(&cells[1..]) } else { compile(&cells) };
                let Some(m) = made else {
                    c.shapes[i].code = Code::Failed;
                    return Found::Nothing;
                };
                c.make_room(m.len() as u64, i, &*self.host);
                let made = self.host.install(&m);
                let s = &mut c.shapes[i];
                match made {
                    Some(f) => {
                        let runs = if register { Vec::new() } else { runs(&cells) };
                        (s.code, s.bytes, s.runs) = (Code::Fn(f), m.len() as u64, runs);
                        c.compiled += 1;
                        c.bytes += m.len() as u64;
                        c.live += m.len() as u64;
                        f
                    }
                    None => {
                        s.code = Code::Failed;
                        return Found::Nothing;
                    }
                }
            }
        };
        if c.shapes[i].register {
            if k != WORD_CELL0 && !heap.is_register_word(w) {
                // A cellular word returned to, which ran as stack code
                // before its twin's code was made.
                return Found::Nothing;
            }
            c.links[slot] = [w.raw(), code as u64];
            return Found::Code(code);
        }
        c.links[slot] = [w.raw(), code as u64];
        if c.shapes[i].runs.get(k.wrapping_sub(WORD_CELL0)).copied().unwrap_or(false) {
            Found::Code(code)
        } else {
            Found::NotHere
        }
    }

    fn run(&self, code: usize, frame: &mut JitFrame) {
        frame.links = self.cache.borrow().links.as_ptr() as usize as u64;
        self.host.call(code, frame);
        if let Some(stops) = &self.stops {
            // A cell left to the machine; or register code's call-out (a
            // `prim`'s primitive the cell at `k`), poll or growth, by `aux`.
            let key = match frame.why {
                0 => Some(stopped_at(frame)),
                JIT_CALLOUT if frame.aux == CALLOUT_ROUTINE | routine("prim") << 8 => {
                    let p = Value::from_raw(stopped_at(frame).0);
                    Some((REF, frame.aux | (if p.is_fixnum() { p.as_fixnum() as u64 } else { 0 }) << 32))
                }
                JIT_CALLOUT => Some((REF, frame.aux)),
                JIT_POLL | JIT_GROW => Some((REF, frame.why << 56)),
                _ => None,
            };
            if let Some(key) = key {
                *stops.borrow_mut().entry(key).or_insert(0) += 1;
            }
        }
        let mut c = self.cache.borrow_mut();
        c.calls += 1;
        c.steps += frame.steps;
    }
}

#[cfg(all(target_arch = "wasm32", feature = "wasm-jit"))]
#[link(wasm_import_module = "fixpt")]
unsafe extern "C" {
    /// Compile and instantiate the module of `len` bytes at `bytes`, its
    /// memory this one's, and put its `run` in this module's table: its
    /// index there, or a negative number if it could not.
    fn jit_install(bytes: *const u8, len: usize) -> i32;
}

#[cfg(all(target_arch = "wasm32", feature = "wasm-jit"))]
#[link(wasm_import_module = "fixpt")]
unsafe extern "C" {
    /// The function at `index` in this module's table, which `jit_install`
    /// put there, taken out: its slot free for another, its module for the
    /// host to collect.
    fn jit_uninstall(index: i32);
}

#[cfg(all(target_arch = "wasm32", feature = "wasm-jit"))]
#[link(wasm_import_module = "fixpt")]
unsafe extern "C" {
    /// Whether the page has asked that the program running stop: nonzero
    /// if so (`docs/web.md`, "Stop").
    fn interrupted() -> i32;
}

/// Whether the page has asked that the program running stop, for
/// `fixpt_runtime::sched::set_interrupt_check`.
#[cfg(all(target_arch = "wasm32", feature = "wasm-jit"))]
pub fn host_interrupted() -> bool {
    // SAFETY: the host's function takes nothing and only reads a flag.
    unsafe { interrupted() != 0 }
}

#[cfg(all(target_arch = "wasm32", feature = "wasm-jit"))]
fn uninstall(f: usize) {
    // SAFETY: the host clears a table slot it filled; nothing runs it after,
    // as the cache no longer names it.
    unsafe { jit_uninstall(f as i32) }
}

#[cfg(all(target_arch = "wasm32", feature = "wasm-jit"))]
fn install(module: &[u8]) -> Option<usize> {
    // SAFETY: the host reads `len` bytes at `bytes`, which are `module`'s,
    // and keeps none of them.
    let i = unsafe { jit_install(module.as_ptr(), module.len()) };
    (i > 0).then_some(i as usize)
}

#[cfg(all(target_arch = "wasm32", feature = "wasm-jit"))]
fn call(f: usize, frame: &mut JitFrame) {
    // SAFETY: on wasm32 a function pointer is an index into the table, and
    // `f` is one `jit_install` put there: a function of type (i32) -> (),
    // which `call_indirect` checks, as this pointer's type is lowered. It
    // reads and writes `frame`, and the data stack only within `frame.ds`
    // up to `frame.limit` values, the room the machine made.
    let run: extern "C" fn(*mut JitFrame) =
        unsafe { std::mem::transmute::<usize, extern "C" fn(*mut JitFrame)>(f) };
    run(frame);
}

/// The cell code stopped at, and the one after it (a `prim`'s primitive),
/// read from the word in memory, as the code reads it.
#[cfg(all(target_arch = "wasm32", feature = "wasm-jit"))]
fn stopped_at(frame: &JitFrame) -> (u64, u64) {
    let field = |k: u64| (frame.word - TAG_BLOBLET - 8 * k) as usize as *const u64;
    // SAFETY: the word is live (no collection since the code ran), so its
    // fields, and its header before them, are memory of the heap's. Code
    // stops at an instruction's first cell, an operand after it; or past
    // the last cell, at the header or the word before it, which are then
    // only counted.
    unsafe {
        let cell = *field(frame.k);
        let next = *field(frame.k + 1);
        (cell, Value::from_raw(next).is_fixnum().then(|| Value::from_raw(next).as_fixnum() as u64).unwrap_or(0))
    }
}

#[cfg(not(all(target_arch = "wasm32", feature = "wasm-jit")))]
fn stopped_at(_: &JitFrame) -> (u64, u64) {
    (0, 0)
}

#[cfg(not(all(target_arch = "wasm32", feature = "wasm-jit")))]
fn install(_: &[u8]) -> Option<usize> {
    None
}

#[cfg(not(all(target_arch = "wasm32", feature = "wasm-jit")))]
fn uninstall(_: usize) {}

#[cfg(not(all(target_arch = "wasm32", feature = "wasm-jit")))]
fn call(_: usize, _: &mut JitFrame) {
    unreachable!("no code is installed here")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `%region-cons`'s number.
    fn rcons() -> i64 {
        fixpt_runtime::PRIMITIVES
            .iter()
            .position(|d| d.name == "%region-cons")
            .expect("rcons") as i64
    }

    /// A host that installs nothing anywhere, and remembers what it let go.
    #[derive(Default)]
    struct Fake {
        gone: RefCell<Vec<usize>>,
    }

    impl Host for Fake {
        fn install(&self, _: &[u8]) -> Option<usize> {
            Some(1)
        }
        fn uninstall(&self, f: usize) {
            self.gone.borrow_mut().push(f);
        }
        fn call(&self, _: usize, _: &mut JitFrame) {}
    }

    /// A cache of shapes 0, 1, 2…, each compiled to function `10 + i` of
    /// `bytes` bytes, and last asked for in the sweeps given.
    fn cache(lasts: &[u64], bytes: u64, max: u64) -> Cache {
        let mut c = Cache { max, ..Cache::default() };
        for (i, &last) in lasts.iter().enumerate() {
            let key: Box<[u64]> = vec![i as u64].into();
            c.by_shape.insert(key.clone(), i);
            c.shapes.push(Shape { key, code: Code::Fn(10 + i), bytes, last, runs: vec![true], ..Shape::default() });
            c.live += bytes;
        }
        c
    }

    #[test]
    fn a_sweep_lets_go_what_was_not_asked_for() {
        let host = Fake::default();
        // Sweeps 0 to 4 made; the fifth now. Shapes last asked for in sweeps
        // 4, 1 and 3: the one of sweep 1 is older than two sweeps.
        let mut c = cache(&[4, 1, 3], 100, u64::MAX);
        c.sweeps = 4;
        c.sweep(&host);
        assert_eq!(*host.gone.borrow(), [11]);
        assert_eq!(c.shapes.len(), 2);
        assert_eq!((c.live, c.evicted), (200, 1));
        // Renumbered, and found by shape under their new numbers.
        assert_eq!(c.by_shape[&[2u64][..]], 1);
        assert_eq!(c.shapes[1].code, Code::Fn(12));
        assert!(c.by_word.is_empty());
    }

    #[test]
    fn past_the_most_bytes_the_least_recently_used_go() {
        let host = Fake::default();
        let mut c = cache(&[5, 2, 7, 3], 100, 400);
        // Room for 150 more: two go, the least recent first, never shape 1.
        c.make_room(150, 1, &host);
        assert_eq!(*host.gone.borrow(), [13, 10]);
        assert_eq!(c.live, 200);
        assert_eq!(c.shapes[3].code, Code::None);
        assert_eq!((c.shapes[3].entries, c.shapes[3].bytes), (0, 0));
        assert!(c.shapes[3].runs.is_empty());
        // Within the most, nothing goes.
        c.make_room(100, 1, &host);
        assert_eq!(host.gone.borrow().len(), 2);
    }

    #[test]
    fn leb128() {
        let enc = |n: i64| {
            let mut v = Vec::new();
            sleb(&mut v, n);
            v
        };
        assert_eq!(enc(0), [0]);
        assert_eq!(enc(-1), [0x7f]);
        assert_eq!(enc(63), [0x3f]);
        assert_eq!(enc(64), [0xc0, 0]);
        assert_eq!(enc(-64), [0x40]);
        assert_eq!(enc(-65), [0xbf, 0x7f]);
        let mut v = Vec::new();
        uleb(&mut v, 624485);
        assert_eq!(v, [0xe5, 0x8e, 0x26]);
    }

    #[test]
    fn a_word_of_nothing_compiled_is_no_module() {
        // Routines of no operand the code leaves to the machine.
        let left: Vec<u64> = ROUTINES[1..PRIMITIVES]
            .iter()
            .filter(|(r, _)| !COMPILED.contains(r) && operands(r) == 0)
            .map(|(r, _)| Value::fixnum(routine(r) as i64).raw())
            .take(3)
            .collect();
        assert_eq!(left.len(), 3);
        assert!(compile(&left).is_none());
    }

    #[test]
    fn code_is_entered_only_where_it_runs_a_while() {
        let w = |n: &str| Value::fixnum(routine(n) as i64).raw();
        let x = |n: i64| Value::fixnum(n).raw();
        // A routine of no operand the code leaves to the machine.
        let left = ROUTINES[1..PRIMITIVES]
            .iter()
            .map(|(r, _)| *r)
            .find(|r| !COMPILED.contains(r) && operands(r) == 0)
            .expect("one");
        // slot 0; slot 0; int-add; then a cell the machine runs.
        let short = [w("slot"), x(0), w("slot"), x(0), w("int-add"), w(left)];
        assert!(runs(&short).iter().all(|r| !r));
        // slot 0; lit 1; int-add; slot 1; int-add; then that: from the
        // first, five cells; from the fourth instruction, two.
        let long = [w("slot"), x(0), w("lit"), x(1), w("int-add"), w("slot"), x(1), w("int-add"), w(left)];
        assert_eq!(runs(&long), [true, false, true, false, false, false, false, false, false]);
        // A return, a call, or a word's cell is worth entering for: it goes
        // on in compiled code.
        let ret = [w("slot"), x(0), w("return")];
        assert_eq!(runs(&ret), [true, false, true]);
        let call = [w("slot"), x(0), w("tailcall"), x(1)];
        assert_eq!(runs(&call), [true, false, true, false]);
        assert_eq!(runs(&[REF, w("exit")]), [true, true]);
        // A tail call of too many values is the machine's, and so is a
        // closure of too many.
        assert!(!does(&[w("tailcall"), x(MAX_TAIL_ARGS + 1)], WORD_CELL0));
        assert!(does(&[w("closure"), REF, x(MAX_FREE)], WORD_CELL0));
        assert!(!does(&[w("closure"), REF, x(MAX_FREE + 1)], WORD_CELL0));
        // Of the runtime's primitives, `rcons` alone.
        assert!(does(&[w("prim"), x(rcons()), x(3)], WORD_CELL0));
        assert!(!does(&[w("prim"), x(rcons() + 1), x(3)], WORD_CELL0));
        // A branch is worth entering for: a loop.
        let back = [w("slot"), x(0), w("branch"), x(-4)];
        assert_eq!(runs(&back), [true, false, true, false]);
    }

    #[test]
    fn every_routine_compiled_makes_a_module() {
        let w = |n: &str| Value::fixnum(routine(n) as i64).raw();
        let x = |n: i64| Value::fixnum(n).raw();
        let mut cells = Vec::new();
        for r in COMPILED {
            cells.push(w(r));
            for _ in 0..operands(r) {
                cells.push(match r {
                    "lit" | "global" => REF,
                    "branch" | "0branch" => x(0),
                    _ => x(2),
                });
            }
            if r == "prim" {
                // `%region-cons` of three, then each of the others.
                let n = cells.len();
                cells[n - 2] = x(rcons());
                cells[n - 1] = x(3);
                for &(name, count) in &INLINE_PRIMS[1..] {
                    let p = fixpt_runtime::PRIMITIVES.iter().position(|d| d.name == name).expect("a primitive");
                    cells.extend([w("prim"), x(p as i64), x(if count == 0 { 3 } else { count })]);
                }
            }
        }
        cells.push(REF);
        cells.push(w("return"));
        let m = compile(&cells).expect("a module");
        assert_eq!(&m[..8], b"\0asm\x01\0\0\0");
        if let Ok(path) = std::env::var("FIXPT_WASM_DUMP_ALL") {
            std::fs::write(path, &m).expect("the module written");
        }
        // Each is run by the code, and is where it is entered: the last
        // few go on to the return, which goes on in compiled code.
        let starts = starts(&cells);
        assert!(starts.iter().all(|&k| does(&cells, k)));
        assert_eq!(runs(&cells).iter().filter(|&&r| r).count(), starts.len());
    }

    #[test]
    fn a_loop_compiles_with_balanced_blocks() {
        let w = |n: &str| Value::fixnum(routine(n) as i64).raw();
        let x = |n: i64| Value::fixnum(n).raw();
        // slot 0; lit 1; int-sub; dup; 0branch +2; branch -9; return
        let cells = [
            w("slot"),
            x(0),
            w("lit"),
            x(1),
            w("int-sub"),
            w("dup"),
            w("0branch"),
            x(2),
            w("branch"),
            x(-9),
            w("return"),
        ];
        let m = compile(&cells).expect("a module");
        assert_eq!(&m[..8], b"\0asm\x01\0\0\0");
        // For a host to validate: `FIXPT_WASM_DUMP=FILE`.
        if let Ok(path) = std::env::var("FIXPT_WASM_DUMP") {
            std::fs::write(path, &m).expect("the module written");
        }
    }
}
