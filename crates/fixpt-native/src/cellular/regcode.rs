//! Register code (PLAN.md 13h′) as machine code, on the machine stack code
//! (cellular words, interpreted or compiled) runs on, so that each may call
//! the other. The two differ in their machine model, not in being compiled:
//! stack code passes and keeps every value on the data stack, register code
//! in registers.
//!
//! `RESULT` is `x0`; `REG1`…`REG8` are `x1`…`x8`; `REG0` is `CLO`. While
//! register code runs, `CUR` is its register word, and `IP`, which it has no
//! use for as an ip, points at the word's last field, so that its constants
//! and global cells are one load away (`cell`). Whatever may collect is a
//! call-out, or a call, and everything live is in the frame by then (the
//! compiler sees to it): afterwards the machine's registers are loaded from
//! the state, `IP` made again, and `RESULT` taken from the data stack, where
//! a call-out, or a return, leaves a value. Those resume points are what the
//! word's resume table lists, so that a return, or a continuation captured
//! in a call-out, comes back to them.
//!
//! A call whose callee's word has compiled register code jumps to it with
//! the arguments in registers; any other pushes them as a stack frame. A
//! stack-code caller enters a word with register code through the word's
//! own entry, which moves the frame's arguments into registers.

use super::*;
use fixpt_heap::layout::regcode::{OPS, REGS};
use fixpt_heap::layout::cellular::{routine, GLOBAL_WRITES, WORD_TWIN};

const RESULT: Reg = 0;
const X12: Reg = 12;

/// `REGk`'s machine register.
fn reg(k: usize) -> Reg {
    if k == 0 { CLO } else { k as Reg }
}

impl Asm {
    /// `RESULT` := primitive `p` (one that never collects) of `RESULT` and
    /// `y`, called in Rust (`pure_call`) with no safepoint, REG1…REG8 and
    /// the link kept on the machine stack around it; its failure a trap.
    fn pure_call(&mut self, p: usize, y: Reg) {
        self.pure_call3(p, y, None);
    }
    /// The same of `RESULT`, `y` and `z` (`prim3imm`).
    fn pure_call3(&mut self, p: usize, y: Reg, z: Option<Reg>) {
        self.e(mov(X14, y));
        if let Some(z) = z {
            self.e(mov(X15, z));
        }
        for r in [1, 3, 5, 7] {
            self.e(stp_pre(r, r + 1, SP, -16));
        }
        self.e(stp_pre(LR, 31, SP, -16));
        self.e(mov(3, X14));
        if z.is_some() {
            self.e(mov(4, X15));
        }
        self.e(mov(2, RESULT));
        self.e(mov(0, ST));
        self.es(&mov_imm64(1, p as u64));
        self.e(ldr(X16, ST, off(offset_of!(State, pure))));
        self.e(blr(X16));
        self.e(mov(X13, 1));
        self.e(ldp_post(LR, 31, SP, 16));
        for r in [7, 5, 3, 1] {
            self.e(ldp_post(r, r + 1, SP, 16));
        }
        self.e(cmp_imm(X13, 0));
        self.trap_if(Cond::Ne, Trap::Prim(String::new()));
    }
    /// The same of `RESULT`, `y`, `z` and `w` (`prim4imm`), each moved to
    /// a scratch register before the registers are kept, and from there to
    /// where Rust takes it.
    fn pure_call4(&mut self, p: usize, y: Reg, z: Reg, w: Reg) {
        self.e(mov(X14, y));
        self.e(mov(X15, z));
        self.e(mov(X11, w));
        for r in [1, 3, 5, 7] {
            self.e(stp_pre(r, r + 1, SP, -16));
        }
        self.e(stp_pre(LR, 31, SP, -16));
        self.e(mov(3, X14));
        self.e(mov(4, X15));
        self.e(mov(5, X11));
        self.e(mov(2, RESULT));
        self.e(mov(0, ST));
        self.es(&mov_imm64(1, p as u64));
        self.e(ldr(X16, ST, off(offset_of!(State, pure))));
        self.e(blr(X16));
        self.e(mov(X13, 1));
        self.e(ldp_post(LR, 31, SP, 16));
        for r in [7, 5, 3, 1] {
            self.e(ldp_post(r, r + 1, SP, 16));
        }
        self.e(cmp_imm(X13, 0));
        self.trap_if(Cond::Ne, Trap::Prim(String::new()));
    }
    /// UTF-8 text (`TODO.md` §306) `x` and offset `y` (`what`, without
    /// its `%fx26-`) into `RESULT`, as `direct.rs`'s `pure_fast` does it:
    /// whether this is one, its fast path emitted. Its header the word
    /// before its bytes, its length in bytes the header's B; its count of
    /// characters that where it is marked all ASCII (§310); the character
    /// at `y`, or the offset after it, only of one byte (ASCII): one of
    /// more, a continuation byte, an offset past the text or not a fixnum,
    /// text not marked, to `slow`. A slice (§310) as a whole one, its bytes
    /// found (`utf8_span`), its count once known its field. Uses X14 to X16; `x` and `y` kept until
    /// it is done. Register code's `prim1` and `prim2` (`x` `RESULT`), and
    /// `inline`'s (`REG1` and `REG2`).
    fn utf8_fast(&mut self, what: &str, x: Reg, y: Reg, slow: Label) -> bool {
        match what {
            "utf8-length" => {
                use fixpt_heap::layout::{H_KIND, utf8_slice};
                let (whole, done) = (self.label(), self.label());
                self.e(ldur(X15, x, field_off(1)));
                self.e(and_low(X14, X15, H_KIND.lo + H_KIND.width));
                self.e(cmp_imm(X14, crate::direct::utf8_ascii_header_low() as u32));
                self.b_cond(Cond::Eq, whole);
                self.e(and_low(X14, X15, 3));
                self.e(cmp_imm(X14, fixpt_heap::value::TAG_HEADER as u32));
                self.b_cond(Cond::Eq, slow);
                self.e(ldur(X15, x, field_off(utf8_slice::COUNT)));
                self.e(tst_low(X15, 3));
                self.b_cond(Cond::Ne, slow);
                self.e(mov(RESULT, X15));
                self.b(done);
                self.bind(whole);
                self.e(lsr_imm(X15, X15, fixpt_heap::layout::H_BYTES.lo));
                self.e(add_lsl(RESULT, XZR, X15, 3));
                self.bind(done);
            }
            "utf8-byte-length" => {
                self.utf8_span(x);
                self.e(mov(RESULT, X15));
            }
            "utf8-ref" | "utf8-next" => {
                self.e(tst_low(y, 3));
                self.b_cond(Cond::Ne, slow);
                self.utf8_span(x);
                self.e(cmp(y, X15));
                self.b_cond(Cond::Hs, slow);
                self.e(asr_imm(X14, y, 3));
                self.e(add(X14, X16, X14));
                self.e(ldurb(X15, X14, -4));
                self.e(cmp_imm(X15, 0x80));
                self.b_cond(Cond::Hs, slow);
                if what == "utf8-ref" {
                    self.value(X16, Value::char('\0'));
                    self.e(add_lsl(RESULT, X16, X15, 8));
                } else {
                    self.e(add_imm(RESULT, y, 8));
                }
            }
            _ => return false,
        }
        true
    }

    /// Where `utf8` `x`'s bytes are, into X16, and its length in bytes into
    /// X15, a fixnum, as `direct::utf8_span` finds them: a whole one's
    /// (its header the word before its bytes), `x` and its header's B; a
    /// slice's (a trailer there, `TODO.md` §310), its owner plus `start`,
    /// and `end - start` (`layout::utf8_slice`). Uses X14; `x` kept.
    fn utf8_span(&mut self, x: Reg) {
        use fixpt_heap::layout::utf8_slice;
        let (slice, done) = (self.label(), self.label());
        self.e(ldur(X15, x, field_off(1)));
        self.e(and_low(X14, X15, 3));
        self.e(cmp_imm(X14, fixpt_heap::value::TAG_HEADER as u32));
        self.b_cond(Cond::Ne, slice);
        self.e(lsr_imm(X15, X15, fixpt_heap::layout::H_BYTES.lo));
        self.e(add_lsl(X15, XZR, X15, 3));
        self.e(mov(X16, x));
        self.b(done);
        self.bind(slice);
        self.e(ldur(X14, x, field_off(utf8_slice::START)));
        self.e(ldur(X15, x, field_off(utf8_slice::END)));
        self.e(sub(X15, X15, X14));
        self.e(ldur(X16, x, field_off(utf8_slice::OWNER)));
        self.e(asr_imm(X14, X14, 3));
        self.e(add(X16, X16, X14));
        self.bind(done);
    }
    /// A view of bytes or of a string (`TODO.md` §310) `x` and index `y`
    /// (`what`, without its `%fx26-`) into `RESULT`, as `direct.rs`'s
    /// `pure_fast` does it: whether this is one, its fast path emitted. Its
    /// length, or the element at `y`, of a whole buffer or a slice, its
    /// elements found (`view_span`); an index past it or not a fixnum to
    /// `slow`. Uses X14 to X16; `x` and `y` kept until it is done. As
    /// `utf8_fast`'s callers call it.
    fn view_fast(&mut self, what: &str, x: Reg, y: Reg, slow: Label) -> bool {
        match what {
            "bytes-length" | "str-length" => {
                self.view_span(x, if what == "str-length" { 2 } else { 0 });
                self.e(mov(RESULT, X15));
            }
            "bytes-u8-ref" | "str-ref" => {
                let str = what == "str-ref";
                self.e(tst_low(y, 3));
                self.b_cond(Cond::Ne, slow);
                self.view_span(x, if str { 2 } else { 0 });
                self.e(cmp(y, X15));
                self.b_cond(Cond::Hs, slow);
                self.e(asr_imm(X14, y, if str { 1 } else { 3 }));
                self.e(add(X14, X16, X14));
                if str {
                    self.e(ldur_w(X15, X14, 4));
                    self.value(X14, Value::char('\0'));
                    self.e(add_lsl(RESULT, X14, X15, 8));
                } else {
                    self.e(ldurb(X15, X14, 4));
                    self.e(add_lsl(RESULT, XZR, X15, 3));
                }
            }
            _ => return false,
        }
        true
    }

    /// Where the elements of view `x` (bytes, `log2` 0, or a string's
    /// characters, `log2` 2) are, into X16, and how many into X15, a fixnum,
    /// as `direct::view_span` finds them: a whole one's, `x` and its
    /// suffix's first word; a slice's, its owner plus `start`'s elements,
    /// and `end - start` (`layout::view_slice`). Uses X14; `x` kept.
    fn view_span(&mut self, x: Reg, log2: u32) {
        use fixpt_heap::layout::view_slice;
        let (slice, done) = (self.label(), self.label());
        self.e(ldur(X15, x, field_off(1)));
        self.e(and_low(X14, X15, 3));
        self.e(cmp_imm(X14, fixpt_heap::value::TAG_HEADER as u32));
        self.b_cond(Cond::Ne, slice);
        self.e(ldur(X15, x, -4));
        self.e(add_lsl(X15, XZR, X15, 3));
        self.e(mov(X16, x));
        self.b(done);
        self.bind(slice);
        self.e(ldur(X14, x, field_off(view_slice::START)));
        self.e(ldur(X15, x, field_off(view_slice::END)));
        self.e(sub(X15, X15, X14));
        self.e(ldur(X16, x, field_off(view_slice::OWNER)));
        self.e(asr_imm(X14, X14, 3 - log2));
        self.e(add(X16, X16, X14));
        self.bind(done);
    }
    /// `modulo`, `quotient`, `*` and `arithmetic-shift` of the fixnums in
    /// `RESULT` and `y`, into `RESULT`, as `direct.rs`'s `pure_fast` does
    /// them: whether this is one, its fast path emitted, to `slow` (the
    /// call) for what it leaves (a bignum, a zero divisor, a result past a
    /// fixnum). Uses X14 to X16; `RESULT` and `y` kept until it is done.
    fn int_fast(&mut self, name: &str, y: Reg, slow: Label) -> bool {
        if !matches!(name, "modulo" | "%fx26-quotient" | "%fx26-mul" | "%fx26-arithmetic-shift") {
            return false;
        }
        let x = RESULT;
        self.e(orr(X15, x, y));
        self.e(tst_low(X15, 3));
        self.b_cond(Cond::Ne, slow);
        match name {
            // A product in 61 bits: the high word only the low's sign.
            "%fx26-mul" => {
                self.e(asr_imm(X14, y, 3));
                self.e(mul(X15, x, X14));
                self.e(smulh(X16, x, X14));
                self.e(asr_imm(X14, X15, 63));
                self.e(cmp(X16, X14));
                self.b_cond(Cond::Ne, slow);
                self.e(mov(RESULT, X15));
            }
            // A quotient past a fixnum is the primitive's; a remainder is
            // `modulo`'s when it has the divisor's sign, or is 0.
            "%fx26-quotient" | "modulo" => {
                self.e(cmp_imm(y, 0));
                self.b_cond(Cond::Eq, slow);
                self.e(sdiv(X15, x, y));
                if name == "%fx26-quotient" {
                    self.e(lsl_imm(X14, X15, 3));
                    self.e(asr_imm(X16, X14, 3));
                    self.e(cmp(X16, X15));
                    self.b_cond(Cond::Ne, slow);
                } else {
                    let signed = self.label();
                    self.e(msub(X14, X15, y, x));
                    self.e(cmp_imm(X14, 0));
                    self.b_cond(Cond::Eq, signed);
                    self.e(eor(X16, X14, y));
                    self.e(cmp_imm(X16, 0));
                    self.b_cond(Cond::Ge, signed);
                    self.e(add(X14, X14, y));
                    self.bind(signed);
                }
                self.e(mov(RESULT, X14));
            }
            // Left while the result stays a fixnum; right (floor) by fewer
            // than 63.
            _ => {
                let (right, done) = (self.label(), self.label());
                self.e(asr_imm(X14, y, 3));
                self.e(cmp(X14, XZR));
                self.b_cond(Cond::Lt, right);
                self.e(cmp_imm(X14, 61));
                self.b_cond(Cond::Ge, slow);
                self.e(lslv(X15, x, X14));
                self.e(asrv(X16, X15, X14));
                self.e(cmp(X16, x));
                self.b_cond(Cond::Ne, slow);
                self.e(mov(RESULT, X15));
                self.b(done);
                self.bind(right);
                self.e(sub(X14, XZR, X14));
                self.e(cmp_imm(X14, 63));
                self.b_cond(Cond::Hs, slow);
                self.e(asrv(X15, x, X14));
                self.e(asr_imm(X15, X15, 3));
                self.e(lsl_imm(RESULT, X15, 3));
                self.bind(done);
            }
        }
        true
    }
    /// `IP` := the address of the running register word's field `fields`,
    /// its last, from which field `f` is `8 × (fields − f)` bytes up.
    fn pool(&mut self, fields: usize) {
        self.e(mov(IP, CUR));
        self.sub_const(IP, IP, 4 + 8 * fields as u64);
    }
    /// `d := n − k`, for a constant `k` of any size (clobbers `X16`).
    fn sub_const(&mut self, d: Reg, n: Reg, k: u64) {
        if k < 4096 {
            self.e(sub_imm(d, n, k as u32));
        } else {
            self.es(&mov_imm64(X16, k));
            self.e(sub(d, n, X16));
        }
    }
    /// `d` := `n + k`, as `sub_const` subtracts: a frame of more than 511
    /// slots is past `add`'s immediate.
    fn add_const(&mut self, d: Reg, n: Reg, k: u64) {
        if k < 4096 {
            self.e(add_imm(d, n, k as u32));
        } else {
            self.es(&mov_imm64(X16, k));
            self.e(add(d, n, X16));
        }
    }
    /// `dst` := field `f` of the running register word.
    fn cell(&mut self, dst: Reg, f: usize, fields: usize) {
        let off = 8 * (fields - f) as u64;
        if off < 32768 {
            self.e(ldr(dst, IP, off as u32));
        } else {
            self.es(&mov_imm64(X16, off));
            self.e(add(X16, IP, X16));
            self.e(ldr(dst, X16, 0));
        }
    }
    /// `dst` := field `f` of the bloblet whose `suffix + 4` is in `b`.
    fn field_of(&mut self, dst: Reg, b: Reg, f: usize) {
        let off = field_off(f);
        if off >= -256 {
            self.e(ldur(dst, b, off));
        } else {
            self.sub_const(X16, b, -off as u64);
            self.e(ldr(dst, X16, 0));
        }
    }
    /// Frame slot `n`: `8n` bytes below `FP`.
    fn slot(&mut self, r: Reg, n: usize, store: bool) {
        let off = 8 * n as i64;
        if off <= 256 {
            self.e(if store { stur(r, FP, -off) } else { ldur(r, FP, -off) });
        } else {
            self.sub_const(X16, FP, off as u64);
            self.e(if store { str(r, X16, 0) } else { ldr(r, X16, 0) });
        }
    }
    /// `IP` := the address of the running word's field `f`, as a cellular
    /// ip is, for what reads the word from where the ip is (`save`).
    fn ip_at(&mut self, f: usize) {
        self.e(mov(IP, CUR));
        self.sub_const(IP, IP, 4 + 8 * f as u64);
    }
    /// Push `REG1`…`REGn`, `REG1` deepest.
    fn push_regs(&mut self, n: usize) {
        if n <= REGS {
            for k in 1..=n {
                self.e(str_pre(reg(k), DSP, -8));
            }
            return;
        }
        // Past `REGS`, the rest are a list in the last register.
        for k in 1..REGS {
            self.e(str_pre(reg(k), DSP, -8));
        }
        self.e(mov(X16, reg(REGS)));
        for _ in REGS..=n {
            self.e(ldur(X13, X16, -1));
            self.e(str_pre(X13, DSP, -8));
            self.e(ldur(X16, X16, 7));
        }
    }
    /// Back from somewhere that may have collected: the value on the data
    /// stack into `RESULT`, and `IP` made again.
    fn resumed(&mut self, fields: usize) {
        self.e(ldr_post(RESULT, DSP, 8));
        self.pool(fields);
        self.relink();
    }
    /// `x30` is the link again, from the frame: after a call or a call-out,
    /// which change it. So it is the link wherever the procedure is, and
    /// leaving the frame need not load it.
    fn relink(&mut self) {
        match self.link {
            Some(m) => self.slot(LR, m, false),
            // A leaf's, kept in the state around its call-out.
            None => self.e(ldr(LR, ST, off(offset_of!(State, leaf_link)))),
        }
    }
    /// A poll in register code, at which a time slice's end leaves the
    /// machine as a cellular poll does (`Asm::fuel`), detail 2, and comes
    /// back at the resume point field `f` names: first pushing the
    /// registers `live` says (bit 0 `RESULT`, bit `k` `REGk`), and a leaf's
    /// link, which reads as a fixnum (the points a `blr` returns to are
    /// 8-aligned); there, popping them, and on. What is pushed are values,
    /// for the collector to scan, and whatever runs meanwhile (the
    /// scheduler's `preempt`) to keep.
    fn poll_regs(&mut self, live: u16, f: usize, fields: usize, resume_at: &mut Vec<(usize, Label)>) {
        self.e(subs_imm(FUEL, FUEL, 1));
        let (out, back, again) = (self.label(), self.label(), self.label());
        self.b_cond(Cond::Eq, out);
        self.bind(back);
        resume_at.push((f, again));
        self.polls.push(Poll { out, back, again, live, f, fields, leaf: self.link });
    }
    /// The polls' code out of line (`poll_regs`).
    fn flush_polls(&mut self) {
        for p in std::mem::take(&mut self.polls) {
            let regs = (0..=REGS).filter(|&k| p.live & (1 << k) != 0).map(|k| if k == 0 { RESULT } else { reg(k) });
            let regs: Vec<Reg> = regs.collect();
            self.bind(p.out);
            for &r in &regs {
                self.e(str_pre(r, DSP, -8));
            }
            if p.leaf.is_none() {
                self.e(str_pre(LR, DSP, -8));
            }
            self.ip_at(p.f);
            let (code, _) = Trap::OutOfFuel.code();
            self.e(movz(X13, code as u32, 0));
            self.e(movz(X14, 2, 0));
            let t = self.trap_common;
            self.b(t);
            // Back, by the resume table, the machine's registers loaded.
            self.bind(p.again);
            self.pool(p.fields);
            if p.leaf.is_none() {
                self.e(ldr_post(LR, DSP, 8));
            }
            for &r in regs.iter().rev() {
                self.e(ldr_post(r, DSP, 8));
            }
            let link = std::mem::replace(&mut self.link, p.leaf);
            if p.leaf.is_some() {
                self.relink();
            }
            self.link = link;
            self.b(p.back);
        }
    }
    /// A call-out to routine `n` with the ip at field `f`: as
    /// [`callout`](Asm::callout), but on, whatever the routine, to the code
    /// after it, or, for control, to the resume point `f` names.
    fn r_callout(&mut self, n: u64, f: usize) {
        self.ip_at(f);
        self.save();
        self.e(mov(0, ST));
        self.e(movz(1, n as u32, 0));
        self.e(ldr(X16, ST, off(offset_of!(State, callout))));
        self.e(blr(X16));
        let exit = self.exit_common;
        self.cbnz(0, exit);
        self.load();
        if CONTROL_CALLOUTS.contains(&ROUTINES[n as usize].0) {
            self.enter_cur(X13);
        }
    }
}

/// Whether runtime primitive `p` is the one called `name`.
fn prim_named(p: usize, name: &str) -> bool {
    fixpt_runtime::PRIMITIVES.get(p).is_some_and(|d| d.name == name)
}

impl Asm {
    /// `what` on `REG1`… into `RESULT`, without calling out; to `slow` when
    /// it cannot be done so.
    /// Room for `n` words: from the heap's free space, short of where a
    /// collection is due, or, with `region`, from the current chunk of the
    /// region whose handle is in `REG1` (`rcons`'s way). Its address in
    /// `X11`, the free space already bumped; to `slow` if there is none.
    fn bump_words(&mut self, n: u32, region: bool, slow: Label) {
        if region {
            self.e(tst_low(1, 3));
            self.b_cond(Cond::Ne, slow);
            self.e(cmp_imm(1, 8 * fixpt_heap::heap::REGION_SLOTS as u32));
            self.b_cond(Cond::Hs, slow);
            self.e(ldr(X13, ST, off(offset_of!(State, regions))));
            self.e(add_lsl(X13, X13, 1, 1));
            self.e(ldp(X14, X15, X13, 0));
        } else {
            self.e(ldr(X13, ST, off(offset_of!(State, top))));
            self.e(ldr(X14, X13, 0));
            self.e(ldr(X15, ST, off(offset_of!(State, alloc_limit))));
        }
        self.e(add_imm(X16, X14, n));
        self.e(cmp(X16, X15));
        self.b_cond(Cond::Hi, slow);
        self.e(ldr(W, ST, off(offset_of!(State, words))));
        self.e(add_lsl(X11, W, X14, 3));
        self.e(str(X16, X13, 0));
    }

    /// A bloblet of `total` fields, the last its trailer, and no suffix, at
    /// `X11`, from `bump_words`: its header (in `X15`), its trailer, and
    /// `RESULT` its pointer. The other fields are the caller's to store,
    /// field `k` at `X11 + 8 (1 + total − k)`.
    fn bloblet_at(&mut self, total: usize) {
        self.e(str(X15, X11, 0));
        self.es(&mov_imm64(X15, fixpt_heap::layout::T_DISTANCE.put(TAG_TRAILER, total as u64)));
        self.e(str(X15, X11, 8 * total as u32));
        self.e(add_imm(RESULT, X11, (8 * (1 + total) + TAG_BLOBLET as usize) as u32));
    }
    /// Store `r` as field `k` of the bloblet of `total` fields at `X11`.
    fn field_at(&mut self, r: Reg, k: usize, total: usize) {
        self.e(str(r, X11, 8 * (1 + total - k) as u32));
    }

    /// `what` on `REG1`…`REGn` (`count` of them) into `RESULT`, without
    /// calling out; to `slow` when it cannot be done so. `word` is the
    /// pool field of a closure's word, for `closure`.
    /// Shape predicate `name` of `src` into `RESULT` (`TODO.md` §56): by
    /// the value's tag, and for a bloblet by its header's kind, the word
    /// before the suffix or as far back as the trailer there says; to `slow`
    /// for anything else (fields and no trailer, a large header). False if
    /// `name` is none. Uses X11 and X13 to X16.
    fn shape_test(&mut self, src: Reg, name: &str, slow: Label) -> bool {
        use fixpt_heap::layout::kind;
        use fixpt_heap::value::{TAG_BLOBLET, TAG_HEADER, TAG_PAIR, TAG_TRAILER};
        let codes: Vec<u32> = match name {
            "pair?" | "char?" | "%fx26-f32?" | "null?" => {
                if name == "pair?" {
                    self.e(and_low(X13, src, 3));
                    self.e(cmp_imm(X13, TAG_PAIR as u32));
                } else if name == "char?" {
                    self.e(and_low(X13, src, 8));
                    self.e(cmp_imm(X13, (Value::char('\0').raw() & 0xFF) as u32));
                } else if name == "%fx26-f32?" {
                    self.e(and_low(X13, src, 8));
                    self.e(cmp_imm(X13, (Value::f32(0.0).raw() & 0xFF) as u32));
                } else {
                    self.value(X13, Value::NULL);
                    self.e(cmp(src, X13));
                }
                self.value(X15, Value::TRUE);
                self.value(X16, Value::FALSE);
                self.e(csel(RESULT, X15, X16, Cond::Eq));
                return true;
            }
            "boolean?" => {
                self.value(X15, Value::FALSE);
                self.value(X16, Value::TRUE);
                self.e(cmp(src, X15));
                self.e(csel(X13, X16, X15, Cond::Eq));
                self.e(cmp(src, X16));
                self.e(csel(RESULT, X16, X13, Cond::Eq));
                return true;
            }
            "symbol?" => vec![const { kind("symbol") }],
            "string?" => vec![const { kind("string") }],
            "exact-integer?" => vec![const { kind("bignum") }],
            "%fx26-array?" => vec![const { kind("bloblet") }],
            "%fx26-box?" => vec![const { kind("box") }],
            "%fx26-sum?" => vec![const { kind("sum") }],
            "%fx26-product?" => vec![const { kind("product") }],
            "%fx26-procedure?" => ["closure", "primitive", "continuation", "cellular-closure", "native-closure", "cellular-continuation"]
                .iter()
                .map(|n| kind(n))
                .collect(),
            _ => return false,
        }
        .into_iter()
        .map(u32::from)
        .collect();
        let (yes, no, have, end) = (self.label(), self.label(), self.label(), self.label());
        if name == "exact-integer?" {
            self.e(tst_low(src, 3));
            self.b_cond(Cond::Eq, yes);
        }
        self.e(and_low(X13, src, 3));
        self.e(cmp_imm(X13, TAG_BLOBLET as u32));
        self.b_cond(Cond::Ne, no);
        self.e(ldur(X16, src, field_off(1)));
        self.e(and_low(X13, X16, 3));
        self.e(cmp_imm(X13, TAG_HEADER as u32));
        self.b_cond(Cond::Eq, have);
        self.e(cmp_imm(X13, TAG_TRAILER as u32));
        self.b_cond(Cond::Ne, slow);
        self.e(sub_imm(X16, X16, TAG_TRAILER as u32));
        self.e(sub(X11, src, X16));
        self.e(ldur(X16, X11, field_off(1)));
        self.bind(have);
        let k = fixpt_heap::layout::H_KIND;
        self.e(ubfx(X13, X16, k.lo, k.width));
        self.e(cmp_imm(X13, fixpt_heap::layout::KIND_EXTENSION as u32));
        self.b_cond(Cond::Eq, slow);
        for c in codes {
            self.e(cmp_imm(X13, c));
            self.b_cond(Cond::Eq, yes);
        }
        self.bind(no);
        self.value(RESULT, Value::FALSE);
        self.b(end);
        self.bind(yes);
        self.value(RESULT, Value::TRUE);
        self.bind(end);
        true
    }

    fn inline_op(&mut self, what: &str, count: usize, word: usize, fields: usize, slow: Label) {
        use fixpt_heap::layout::cellular::{CLOSURE_FREE0, CLOSURE_WORD};
        use fixpt_heap::value::make_header;
        match what {
            // A closure over `REG1`…`REGn`: the `closure` routine's object,
            // or `%region-closure`'s in the region in `REG1`, whose word is
            // the last operand.
            "closure" | "region-closure" => {
                let region = what == "region-closure";
                let frees: Vec<Reg> = if region { (2..count).map(reg).collect() } else { (1..=count).map(reg).collect() };
                let total = frees.len() + 2;
                self.bump_words(1 + total as u32, region, slow);
                self.es(&mov_imm64(X15, make_header(const { fixpt_heap::layout::kind("cellular-closure") }, total, 0)));
                self.bloblet_at(total);
                if region {
                    self.field_at(reg(count), CLOSURE_WORD, total);
                } else {
                    self.cell(X15, word, fields);
                    self.field_at(X15, CLOSURE_WORD, total);
                }
                for (i, r) in frees.iter().enumerate() {
                    self.field_at(*r, CLOSURE_FREE0 + i, total);
                }
            }
            // A sum or a product (`%make-frozen`): `REG1` its kind, a fixnum,
            // whose bits are the header's kind as they are; its fields frozen.
            // Or `%region-make-frozen`'s, `region-frozen`, in the region in
            // `REG1` (`rcons`'s way), `REG2` its kind, its fields the rest.
            "frozen" | "region-frozen" => {
                let region = what == "region-frozen";
                let first = if region { 3 } else { 2 };
                let total = count + 2 - first;
                self.bump_words(1 + total as u32, region, slow);
                let h = make_header(0, total, 0);
                let h = fixpt_heap::layout::H_FIELDS_FROZEN.put(h, 1);
                let h = fixpt_heap::layout::H_SUFFIX_FROZEN.put(h, 1);
                self.es(&mov_imm64(X15, h));
                self.e(add(X15, X15, reg(first - 1)));
                self.bloblet_at(total);
                for j in first..=count {
                    self.field_at(reg(j), j + 2 - first, total);
                }
            }
            // A mutable bloblet of no suffix (`%make-bloblet`, `REG1` its
            // suffix's bytes, 0, else the call-out): its fields the rest of
            // the registers, as `frozen`'s are, but writable (`TODO.md` §57).
            "bloblet" => {
                let total = count;
                self.cbnz(1, slow);
                self.bump_words(1 + total as u32, false, slow);
                self.es(&mov_imm64(X15, make_header(const { fixpt_heap::layout::kind("bloblet") }, total, 0)));
                self.bloblet_at(total);
                for j in 2..=count {
                    self.field_at(reg(j), j, total);
                }
            }
            // `rnew`: a box in the region in `REG1`, holding `REG2`.
            "rnew" => {
                self.bump_words(3, true, slow);
                self.es(&mov_imm64(X15, make_header(fixpt_heap::ObjType::Box as u8, 2, 0)));
                self.bloblet_at(2);
                self.field_at(2, 2, 2);
            }
            // `new` (`%make-box`): a box in the heap, holding `REG1`.
            "box" => {
                self.bump_words(3, false, slow);
                self.es(&mov_imm64(X15, make_header(fixpt_heap::ObjType::Box as u8, 2, 0)));
                self.bloblet_at(2);
                self.field_at(1, 2, 2);
            }
            // Field `REG2` (8k, a fixnum) of the bloblet in `REG1`, whose
            // trailer says how many it has: 2 ≤ k ≤ F, else the call-out
            // reports it.
            "field@" => {
                self.e(ldur(X16, 1, field_off(1)));
                self.e(and_low(X13, X16, 3));
                self.e(cmp_imm(X13, TAG_TRAILER as u32));
                self.b_cond(Cond::Ne, slow);
                self.e(cmp_imm(2, 16));
                self.b_cond(Cond::Lt, slow);
                self.e(sub_imm(X16, X16, TAG_TRAILER as u32));
                self.e(cmp(2, X16));
                self.b_cond(Cond::Gt, slow);
                self.e(sub(X11, 1, 2));
                self.e(ldur(RESULT, X11, -4));
            }
            // How many fields the bloblet in `REG1` has, by its trailer.
            "fields" => {
                self.e(ldur(X16, 1, field_off(1)));
                self.e(and_low(X13, X16, 3));
                self.e(cmp_imm(X13, TAG_TRAILER as u32));
                self.b_cond(Cond::Ne, slow);
                self.e(sub_imm(RESULT, X16, TAG_TRAILER as u32));
            }
            // `%bloblet-set!`: `REG3` into field `REG2` (8k) of the bloblet in
            // `REG1`, 2 ≤ k ≤ F as `field@` checks; unspecified. Its fields
            // frozen (by an alias whose type does not say so), the call-out
            // refuses it.
            "field!" => {
                self.e(ldur(X16, 1, field_off(1)));
                self.e(and_low(X13, X16, 3));
                self.e(cmp_imm(X13, TAG_TRAILER as u32));
                self.b_cond(Cond::Ne, slow);
                self.e(cmp_imm(2, 16));
                self.b_cond(Cond::Lt, slow);
                self.e(sub_imm(X16, X16, TAG_TRAILER as u32));
                self.e(cmp(2, X16));
                self.b_cond(Cond::Gt, slow);
                // The header: F + 1 words before the suffix.
                self.e(sub(X11, 1, X16));
                self.e(ldur(X13, X11, -12));
                let frozen = fixpt_heap::layout::H_FIELDS_FROZEN;
                self.e(ubfx(X13, X13, frozen.lo, 1));
                self.cbnz(X13, slow);
                self.e(sub(X11, 1, 2));
                self.e(stur(3, X11, -4));
                self.es(&barrier(X11, -4, 3, ST, super::barrier_at(), X13, X16, 17));
                self.value(RESULT, Value::UNSPECIFIED);
            }
            // `char-whitespace?` of an ASCII character: tab to carriage
            // return, or space. Past ASCII, Unicode's say, called out.
            "whitespace" => {
                self.e(asr_imm(X13, 1, 8));
                self.e(cmp_imm(X13, 128));
                self.b_cond(Cond::Hs, slow);
                self.value(X15, Value::TRUE);
                self.value(X16, Value::FALSE);
                self.e(sub_imm(X14, X13, 9));
                self.e(cmp_imm(X14, 4));
                self.e(csel(RESULT, X15, X16, Cond::Ls));
                self.e(cmp_imm(X13, 32));
                self.e(csel(RESULT, X15, RESULT, Cond::Eq));
            }
            // `%symbol-hash`: the hash a symbol keeps, its field 1 of 3
            // (the checker has seen that it is a symbol).
            "symbol-hash" => {
                self.e(ldur(RESULT, 1, field_off(3)));
            }
            // Type tests of any value: the fixnum, character and boolean
            // ones by the value alone.
            "fixnum?" => {
                self.e(tst_low(1, 3));
                self.value(X15, Value::TRUE);
                self.value(X16, Value::FALSE);
                self.e(csel(RESULT, X15, X16, Cond::Eq));
            }
            "char?" | "f32?" => {
                self.e(and_low(X13, 1, 8));
                let tag = if what == "char?" { Value::char('\0') } else { Value::f32(0.0) };
                self.e(cmp_imm(X13, (tag.raw() & 0xFF) as u32));
                self.value(X15, Value::TRUE);
                self.value(X16, Value::FALSE);
                self.e(csel(RESULT, X15, X16, Cond::Eq));
            }
            "boolean?" => {
                self.value(X15, Value::FALSE);
                self.value(X16, Value::TRUE);
                self.e(cmp(1, X15));
                self.e(csel(RESULT, X16, X15, Cond::Eq));
                self.e(cmp(1, X16));
                self.e(csel(RESULT, X16, RESULT, Cond::Eq));
            }
            // `symbol?` and `string?`: a bloblet whose header says so. The
            // header is the word before the suffix when there are no
            // fields, or as far back as the trailer there says. Anything
            // else (a large object's extension, no trailer) calls out.
            // `int`'s bit operations of fixnums (`TODO.md` §56); a bignum
            // calls out.
            "bit-and" | "bit-ior" | "bit-xor" => {
                self.e(orr(X13, 1, 2));
                self.e(tst_low(X13, 3));
                self.b_cond(Cond::Ne, slow);
                self.e(match what {
                    "bit-and" => and(RESULT, 1, 2),
                    "bit-ior" => orr(RESULT, 1, 2),
                    _ => eor(RESULT, 1, 2),
                });
            }
            "bit-not" => {
                self.e(tst_low(1, 3));
                self.b_cond(Cond::Ne, slow);
                self.e(sub(RESULT, XZR, 1));
                self.e(sub_imm(RESULT, RESULT, 8));
            }
            "pair?" => {
                self.e(and_low(X13, 1, 3));
                self.e(cmp_imm(X13, fixpt_heap::value::TAG_PAIR as u32));
                self.value(X15, Value::TRUE);
                self.value(X16, Value::FALSE);
                self.e(csel(RESULT, X15, X16, Cond::Eq));
            }
            // The same of the shapes of FX-26's unions (`TODO.md` §56): an
            // exact integer, a fixnum or a bignum; a plain bloblet, an
            // array; a procedure, of any machine's.
            "symbol?" | "string?" | "exact-integer?" | "array?" | "box?" | "sum?" | "product?" | "procedure?" => {
                use fixpt_heap::layout::kind;
                let codes: Vec<u32> = match what {
                    "symbol?" => vec![const { kind("symbol") }],
                    "string?" => vec![const { kind("string") }],
                    "exact-integer?" => vec![const { kind("bignum") }],
                    "array?" => vec![const { kind("bloblet") }],
                    "box?" => vec![const { kind("box") }],
                    "sum?" => vec![const { kind("sum") }],
                    "product?" => vec![const { kind("product") }],
                    _ => ["closure", "primitive", "continuation", "cellular-closure", "native-closure", "cellular-continuation"]
                        .iter()
                        .map(|n| kind(n))
                        .collect(),
                }
                .into_iter()
                .map(u32::from)
                .collect();
                let (no, have, end, yes) = (self.label(), self.label(), self.label(), self.label());
                if what == "exact-integer?" {
                    self.e(tst_low(1, 3));
                    self.b_cond(Cond::Eq, yes);
                }
                self.e(and_low(X13, 1, 3));
                self.e(cmp_imm(X13, TAG_BLOBLET as u32));
                self.b_cond(Cond::Ne, no);
                self.e(ldur(X16, 1, field_off(1)));
                self.e(and_low(X13, X16, 3));
                self.e(cmp_imm(X13, fixpt_heap::value::TAG_HEADER as u32));
                self.b_cond(Cond::Eq, have);
                self.e(cmp_imm(X13, TAG_TRAILER as u32));
                self.b_cond(Cond::Ne, slow);
                self.e(sub_imm(X16, X16, TAG_TRAILER as u32));
                self.e(sub(X11, 1, X16));
                self.e(ldur(X16, X11, field_off(1)));
                self.bind(have);
                let k = fixpt_heap::layout::H_KIND;
                self.e(ubfx(X13, X16, k.lo, k.width));
                self.e(cmp_imm(X13, fixpt_heap::layout::KIND_EXTENSION as u32));
                self.b_cond(Cond::Eq, slow);
                for c in codes {
                    self.e(cmp_imm(X13, c));
                    self.b_cond(Cond::Eq, yes);
                }
                self.bind(no);
                self.value(RESULT, Value::FALSE);
                self.b(end);
                self.bind(yes);
                self.value(RESULT, Value::TRUE);
                self.bind(end);
            }
            // `char-numeric?` of an ASCII character: `0` to `9`. Past
            // ASCII, Unicode's say, called out.
            "numeric" => {
                self.e(asr_imm(X13, 1, 8));
                self.e(cmp_imm(X13, 128));
                self.b_cond(Cond::Hs, slow);
                self.value(X15, Value::TRUE);
                self.value(X16, Value::FALSE);
                self.e(sub_imm(X14, X13, '0' as u32));
                self.e(cmp_imm(X14, 9));
                self.e(csel(RESULT, X15, X16, Cond::Ls));
            }
            // `%fx26-char-in?`: whether the character in `REG1` is one of
            // the string in `REG2`'s, 32 bits each after its length.
            "char-in" => {
                let (again, yes, no, end) = (self.label(), self.label(), self.label(), self.label());
                self.e(asr_imm(X13, 1, 8));
                self.e(ldur(X15, 2, -4));
                self.e(mov(X14, 2));
                self.bind(again);
                self.cbz(X15, no);
                self.e(ldur_w(X10, X14, 4));
                self.e(cmp(X10, X13));
                self.b_cond(Cond::Eq, yes);
                self.e(add_imm(X14, X14, 4));
                self.e(sub_imm(X15, X15, 1));
                self.b(again);
                self.bind(yes);
                self.value(RESULT, Value::TRUE);
                self.b(end);
                self.bind(no);
                self.value(RESULT, Value::FALSE);
                self.bind(end);
            }
            // `string=?` of two strings: their lengths, then their
            // characters, 32 bits each.
            "string=" => {
                let (again, yes, no, end) = (self.label(), self.label(), self.label(), self.label());
                self.e(ldur(X15, 1, -4));
                self.e(ldur(X16, 2, -4));
                self.e(cmp(X15, X16));
                self.b_cond(Cond::Ne, no);
                self.e(mov(X13, 1));
                self.e(mov(X14, 2));
                self.bind(again);
                self.cbz(X15, yes);
                self.e(ldur_w(X10, X13, 4));
                self.e(ldur_w(X11, X14, 4));
                self.e(cmp(X10, X11));
                self.b_cond(Cond::Ne, no);
                self.e(add_imm(X13, X13, 4));
                self.e(add_imm(X14, X14, 4));
                self.e(sub_imm(X15, X15, 1));
                self.b(again);
                self.bind(yes);
                self.value(RESULT, Value::TRUE);
                self.b(end);
                self.bind(no);
                self.value(RESULT, Value::FALSE);
                self.bind(end);
            }
            // `modulo` of two fixnums, whose bits are their values times
            // 8: the quotient's sign rounded toward zero, the remainder the
            // divisor's sign, as Scheme's `modulo` has it. Division by zero
            // is the call-out's to report.
            // Fixnums only: a bignum (`u64->int` makes one) is the
            // primitive's.
            "modulo" => {
                let end = self.label();
                self.e(orr(X13, 1, 2));
                self.e(tst_low(X13, 3));
                self.b_cond(Cond::Ne, slow);
                self.cbz(2, slow);
                self.e(sdiv(X13, 1, 2));
                self.e(msub(RESULT, X13, 2, 1));
                self.cbz(RESULT, end);
                self.e(eor(X14, RESULT, 2));
                self.e(cmp_imm(X14, 0));
                self.b_cond(Cond::Ge, end);
                self.e(add(RESULT, RESULT, 2));
                self.bind(end);
            }
            _ => self.inline(what, slow),
        }
    }

    fn inline(&mut self, what: &str, slow: Label) {
        match what {
            // A pair from the heap's free space, if there is room short of
            // where a collection is due: `top` bumped by two words.
            "cons" => {
                self.e(ldr(W, ST, off(offset_of!(State, words))));
                self.e(ldr(X13, ST, off(offset_of!(State, top))));
                self.e(ldr(X14, X13, 0));
                self.e(ldr(X15, ST, off(offset_of!(State, alloc_limit))));
                self.e(add_imm(X16, X14, 2));
                self.e(cmp(X16, X15));
                self.b_cond(Cond::Hi, slow);
                // The pair's address, and, off the path from `top` to the
                // result, its tag added to the base first.
                self.e(add_lsl(X11, W, X14, 3));
                self.e(add_imm(W, W, TAG_PAIR as u32));
                self.e(stp(1, 2, X11, 0));
                self.e(str(X16, X13, 0));
                self.e(add_lsl(RESULT, W, X14, 3));
            }
            // A string's length is its suffix's first word; its characters
            // follow, two to a word.
            "string-length" => {
                self.e(mov(X11, 1));
                self.e(ldur(X15, X11, -4));
                self.e(add_lsl(RESULT, XZR, X15, 3));
            }
            "string-ref" => {
                self.e(mov(X11, 1));
                self.e(ldur(X15, X11, -4));
                self.e(asr_imm(X13, 2, 3));
                self.e(cmp(X13, X15));
                self.b_cond(Cond::Hs, slow);
                self.e(add_lsl(X14, X11, X13, 2));
                self.e(ldur_w(X15, X14, 4));
                self.value(X16, Value::char('\0'));
                self.e(add_lsl(RESULT, X16, X15, 8));
            }
            // UTF-8 text (`TODO.md` §306) in `REG1`, an offset in `REG2`.
            "utf8-length" | "utf8-byte-length" | "utf8-ref" | "utf8-next" => {
                self.utf8_fast(what, 1, 2, slow);
            }
            // A view (`TODO.md` §310) in `REG1`, an index in `REG2`.
            "bytes-length" | "bytes-u8-ref" | "str-length" | "str-ref" => {
                self.view_fast(what, 1, 2, slow);
            }
            // A pair in a region's current chunk, if the handle has a slot
            // in the heap's table and the chunk has room: its fill bumped
            // by two words. Anything else calls in: `#f`, the heap's; a
            // region with no chunk yet, or a full one (its fill and end
            // are 0 when it has none).
            "rcons" => {
                self.e(tst_low(1, 3));
                self.b_cond(Cond::Ne, slow);
                self.e(cmp_imm(1, 8 * fixpt_heap::heap::REGION_SLOTS as u32));
                self.b_cond(Cond::Hs, slow);
                self.e(ldr(X13, ST, off(offset_of!(State, regions))));
                self.e(add_lsl(X13, X13, 1, 1));
                self.e(ldp(X14, X15, X13, 0));
                self.e(add_imm(X16, X14, 2));
                self.e(cmp(X16, X15));
                self.b_cond(Cond::Hi, slow);
                self.e(ldr(X15, ST, off(offset_of!(State, words))));
                self.e(add_lsl(X11, X15, X14, 3));
                self.e(stp(2, 3, X11, 0));
                self.e(str(X16, X13, 0));
                self.e(add_imm(RESULT, X11, TAG_PAIR as u32));
            }
            other => unreachable!("{other} is not done inline"),
        }
    }
}

/// A register word's machine code: its register entry first, then an
/// instruction's code after another; and where each cell's resume point
/// is (`-1` for none), for [`NativeMachine::install`].
pub fn assemble_register_word(heap: &Heap, rw: Value, far: [i64; 2]) -> Result<(Vec<u32>, Vec<i64>), String> {
    // Its phase (`TODO.md` §252).
    let _phase = fixpt_memmgmt::phases::enter("rust-compile");
    assemble_register_word_as(heap, rw, far, false)
}

/// Which registers each instruction of register code `cells` may read
/// before writing, as it begins, as a mask: bit 0 `RESULT`, bit `k`
/// `REGk` (`REG0`, the closure, is in the state, and not counted). What may
/// collect (a call, a call-out) leaves none of REG1…REG8 as it was, which
/// the compilers never read again before writing; so it is taken to write
/// them all. For a time slice's end at a poll, which keeps only these
/// (`poll_regs`).
pub(crate) fn liveness(cells: &[Value], starts: &[bool]) -> Vec<u16> {
    let all_regs: u16 = 0b1_1111_1110;
    let upto = |n: usize| -> u16 { (1u16 << (n.min(REGS) + 1)) - 2 };
    let bit = |k: usize| -> u16 { if k == 0 || k > REGS { 0 } else { 1 << k } };
    const NONE: u32 = u32::MAX;
    // Each instruction's start, uses, defs, and up to two successors.
    let mut info: Vec<(u32, u16, u16, u32, u32)> = Vec::with_capacity(cells.len() / 2 + 1);
    let mut i = 0;
    while i < cells.len() {
        let (name, n, _) = OPS[cells[i].as_fixnum() as usize];
        let o = |j: usize| cells[i + 1 + j].as_fixnum() as usize;
        let next = i + 1 + n;
        let (uses, defs): (u16, u16) = match name {
            "args" => (0, upto(o(0))),
            "vargs" => (0, all_regs),
            "const" | "global" | "lexical" | "stack" => (0, 1),
            "setglbl" | "setstk" | "branchf" | "brancht" | "return" => (1, 0),
            "reg" => (bit(o(0)), 1),
            "setreg" => (1, bit(o(0))),
            "movereg" => (bit(o(0)), bit(o(1))),
            "load" => (0, bit(o(0))),
            "store" => (bit(o(0)), 0),
            "op1" | "op2imm" | "field" | "prim1" | "prim2imm" => (1, 1),
            "op2" | "prim2" | "setfield" => (1 | bit(o(1)), if name == "setfield" { 0 } else { 1 }),
            "prim3imm" => (1 | bit(o(2)), 1),
            "prim4imm" => (1 | bit(o(2)) | bit(o(3)), 1),
            "prim" | "lambda" | "cellular" => (upto(o(1)), 1 | all_regs),
            "invoke" | "invokeself" => (upto(o(0)) | if name == "invoke" { 1 } else { 0 }, 1 | all_regs),
            "tailinvoke" => (1 | upto(o(0)), 0),
            _ => (0, 0),
        };
        let fall = if matches!(name, "return" | "tailinvoke" | "branch") { NONE } else { next as u32 };
        let jump = match name {
            "branch" | "branchf" | "brancht" => (i as i64 + 2 + cells[i + 1].as_fixnum()) as u32,
            "global-guard" => (i as i64 + 4 + cells[i + 3].as_fixnum()) as u32,
            _ => NONE,
        };
        info.push((i as u32, uses, defs, fall, jump));
        i = next;
    }
    let mut live = vec![0u16; cells.len() + 1];
    let _ = starts;
    loop {
        let mut changed = false;
        for &(i, uses, defs, fall, jump) in info.iter().rev() {
            let at = |s: u32| if s == NONE { 0 } else { live[s as usize] };
            let inn = uses | ((at(fall) | at(jump)) & !defs);
            if inn != live[i as usize] {
                live[i as usize] = inn;
                changed = true;
            }
        }
        if !changed {
            return live;
        }
    }
}

/// [`assemble_register_word`], with every conditional branch long if
/// `long`: a word of hundreds of thousands of instructions has branches
/// to its trap stubs and slow paths, placed at its end, that a conditional
/// branch's ±1 MB cannot reach (PLAN.md B1, `mllang-bench/fx/ocaml/boyer.fx`).
fn assemble_register_word_as(heap: &Heap, rw: Value, far: [i64; 2], long: bool) -> Result<(Vec<u32>, Vec<i64>), String> {
    let fields = heap.bloblet_head(rw).fields;
    let cells: Vec<Value> = heap.bloblet_fields_from(rw, WORD_CELL0);
    let mut starts = vec![false; cells.len() + 1];
    let mut i = 0;
    while i < cells.len() {
        starts[i] = true;
        i += 1 + OPS[cells[i].as_fixnum() as usize].1;
    }
    let mut a = Asm::new();
    a.in_regcode = true;
    a.long_branches = long;
    let labels: Vec<Label> = (0..=cells.len()).map(|_| a.label()).collect();
    let mut resume = vec![-1i64; cells.len()];
    // Polls' resume points: each field, and its code's label.
    let mut resume_at: Vec<(usize, Label)> = Vec::new();
    let far_exit = a.exit_common;
    let near_exit = a.label();
    a.exit_common = near_exit;
    // What each loop's poll keeps: only a word with a loop needs it, and
    // the pass is not free (a third of assembling register code, done for
    // every word).
    let looped = {
        let mut i = 0;
        let mut any = false;
        while i < cells.len() && !any {
            let (name, n, _) = OPS[cells[i].as_fixnum() as usize];
            any = name == "branch" && cells[i + 1].as_fixnum() < -1;
            i += 1 + n;
        }
        any
    };
    let live = if looped { liveness(&cells, &starts) } else { Vec::new() };
    // The register entry. Its poll keeps the arguments, REG1…REGn, unless
    // they are counted (`vargs`, whose count is in X9 then).
    let entry = a.label();
    a.bind(entry);
    match OPS[cells[0].as_fixnum() as usize].0 {
        "args" => {
            let n = cells[1].as_fixnum() as usize;
            a.poll_regs((1u16 << (n.min(REGS) + 1)) - 2, WORD_CELL0 + 1, fields, &mut resume_at);
        }
        _ => a.fuel(),
    }
    a.rs_limit();
    a.pool(fields);
    // Where a backward branch goes: a loop's head, 32-aligned (words are),
    // so that the loop's speed does not depend on where the word lands.
    let mut loop_heads = vec![false; cells.len() + 1];
    let mut j = 0;
    while j < cells.len() {
        let (name, n, _) = OPS[cells[j].as_fixnum() as usize];
        if matches!(name, "branch" | "branchf" | "brancht" | "global-guard") {
            let to = j as i64 + 1 + n as i64 + cells[j + n].as_fixnum();
            if to <= j as i64 {
                loop_heads[to as usize] = true;
            }
        }
        j += 1 + n;
    }
    let mut i = 0;
    while i < cells.len() {
        if loop_heads[i] {
            while a.here() % 8 != 0 {
                a.e(NOP);
            }
        }
        a.bind(labels[i]);
        let (name, n, _) = OPS[cells[i].as_fixnum() as usize];
        let o = |j: usize| cells[i + 1 + j];
        let f = |j: usize| WORD_CELL0 + i + 1 + j;
        let next = i + 1 + n;
        let k = |v: Value| v.as_fixnum() as usize;
        match name {
            "args" => {}
            "const" => {
                let v = o(0);
                if v.is_fixnum() || v.raw() & 7 == 3 {
                    a.es(&mov_imm64(RESULT, v.raw()));
                } else {
                    a.cell(RESULT, f(0), fields);
                }
            }
            "global" | "setglbl" => {
                a.cell(X16, f(0), fields);
                a.e(mov(X11, X16));
                a.e(if name == "global" { ldur(RESULT, X11, field_off(2)) } else { stur(RESULT, X11, field_off(2)) });
                if name == "setglbl" {
                    // One more write, for the guards (`global-guard`).
                    a.e(ldur(X16, X11, field_off(GLOBAL_WRITES)));
                    a.e(add_imm(X16, X16, Value::fixnum(1).raw() as u32));
                    a.e(stur(X16, X11, field_off(GLOBAL_WRITES)));
                    a.es(&barrier(X11, field_off(2), RESULT, ST, super::barrier_at(), X13, X16, 17));
                }
            }
            "reg" => a.e(mov(RESULT, reg(k(o(0))))),
            "setreg" => a.e(mov(reg(k(o(0))), RESULT)),
            "movereg" => a.e(mov(reg(k(o(1))), reg(k(o(0))))),
            "lexical" => {
                a.e(mov(X11, CLO));
                a.field_of(RESULT, X11, CLOSURE_FREE0 + k(o(0)));
            }
            // A frame of `m` slots, and below them the link: where a call
            // by `blr` returns to, which a call from this frame replaces.
            // The collector scans the frame, and the link reads as a
            // fixnum: every point a `blr` returns to is 8-aligned (as
            // Larceny aligns its return points), and a call no `blr` made
            // has 0 (the adapter).
            "save" => {
                let m = k(o(0));
                a.link = Some(m);
                a.sub_const(DSP, DSP, 8 * (m as u64 + 1));
                a.value(X15, Value::FALSE);
                for s in 1..=m {
                    a.e(str(X15, DSP, 8 * s as u32));
                }
                a.e(str(LR, DSP, 0));
                a.add_const(FP, DSP, 8 * m as u64);
                a.ds_limit();
            }
            "pop" => {
                let m = k(o(0));
                a.add_const(DSP, DSP, 8 * (m as u64 + 1));
            }
            "stack" => a.slot(RESULT, k(o(0)), false),
            "setstk" => a.slot(RESULT, k(o(0)), true),
            "load" => a.slot(reg(k(o(0))), k(o(1)), false),
            "store" => a.slot(reg(k(o(0))), k(o(1)), true),
            "op1" => match ROUTINES[k(o(0))].0 {
                r @ ("pair-car" | "pair-cdr") => {
                    // A list may be `nil`: `car` of it traps.
                    a.e(and_low(X13, RESULT, 3));
                    a.e(cmp_imm(X13, TAG_PAIR as u32));
                    a.trap_if(Cond::Ne, Trap::Type { routine: if r == "pair-car" { "pair-car" } else { "pair-cdr" } });
                    a.e(ldur(RESULT, RESULT, if r == "pair-car" { -1 } else { 7 }));
                }
                r => return Err(format!("op1 {r} in register code")),
            },
            "op2" | "op2imm" => {
                let other = if name == "op2" {
                    reg(k(o(1)))
                } else {
                    let v = o(1);
                    if v.is_fixnum() || v.raw() & 7 == 3 {
                        a.es(&mov_imm64(X13, v.raw()));
                    } else {
                        a.cell(X13, f(1), fields);
                    }
                    X13
                };
                // Ints: fixnums here; a bignum, or a sum past a fixnum, the
                // runtime's, called with no safepoint (PLAN.md, Q2).
                let r = ROUTINES[k(o(0))].0;
                let slow_prim = match r {
                    "int-add" => Some("%fx26-add"),
                    "int-sub" => Some("%fx26-sub"),
                    "int-less" => Some("%fx26-int-less"),
                    "int-eq" => Some("%fx26-int-eq"),
                    _ => None,
                };
                let (slow, done) = (a.label(), a.label());
                if slow_prim.is_some() {
                    a.e(orr(X15, RESULT, other));
                    a.e(tst_low(X15, 3));
                    a.b_cond(Cond::Ne, slow);
                }
                match r {
                    "int-add" | "int-sub" => {
                        a.e(if r == "int-add" { adds(X15, RESULT, other) } else { subs(X15, RESULT, other) });
                        a.b_cond(Cond::Vs, slow);
                        a.e(mov(RESULT, X15));
                    }
                    "int-less" | "eq" | "int-eq" => {
                        a.e(cmp(RESULT, other));
                        a.value(X16, Value::TRUE);
                        a.value(X15, Value::FALSE);
                        a.e(csel(RESULT, X16, X15, if r == "int-less" { Cond::Lt } else { Cond::Eq }));
                    }
                    r => return Err(format!("{name} {r} in register code")),
                }
                if let Some(pn) = slow_prim {
                    a.b(done);
                    a.bind(slow);
                    let p = fixpt_runtime::PRIMITIVES.iter().position(|d| d.name == pn).expect("a primitive");
                    a.pure_call(p, other);
                    a.bind(done);
                }
            }
            // A primitive that never collects: called with no safepoint,
            // REG1…REG8 and the link kept on the machine stack around it.
            "prim1" | "prim2" | "prim2imm" => {
                let p = k(o(0));
                if !fixpt_runtime::PRIMITIVES.get(p).is_some_and(|d| fixpt_runtime::never_collects(d.name)) {
                    return Err(format!("`{name}` of primitive {p}, which may collect"));
                }
                let y = match name {
                    "prim2" => reg(k(o(1))),
                    "prim2imm" => {
                        let v = o(1);
                        if v.is_fixnum() || v.raw() & 7 == 3 {
                            a.es(&mov_imm64(X13, v.raw()));
                        } else {
                            a.cell(X13, f(1), fields);
                        }
                        X13
                    }
                    _ => X13,
                };
                // A shape predicate in line (`TODO.md` §56); the call for
                // what it leaves.
                let (slow, done) = (a.label(), a.label());
                let pname = fixpt_runtime::PRIMITIVES[p].name;
                // Fixnum arithmetic in line too, as `direct.rs`'s
                // `pure_fast`: the front end runs here.
                // And UTF-8 text's, as `inline`'s.
                let text = pname.strip_prefix("%fx26-").unwrap_or("");
                if (name == "prim1" && a.shape_test(RESULT, pname, slow))
                    || (name != "prim1" && a.int_fast(pname, y, slow))
                    || a.utf8_fast(text, RESULT, y, slow)
                    || a.view_fast(text, RESULT, y, slow)
                {
                    a.b(done);
                    a.bind(slow);
                    a.pure_call(p, y);
                    a.bind(done);
                } else {
                    a.pure_call(p, y);
                }
            }
            // Of three: `RESULT`, a constant, `REGk`.
            "prim3imm" => {
                let p = k(o(0));
                if !fixpt_runtime::PRIMITIVES.get(p).is_some_and(|d| fixpt_runtime::never_collects(d.name)) {
                    return Err(format!("`{name}` of primitive {p}, which may collect"));
                }
                let v = o(1);
                if v.is_fixnum() || v.raw() & 7 == 3 {
                    a.es(&mov_imm64(X13, v.raw()));
                } else {
                    a.cell(X13, f(1), fields);
                }
                a.pure_call3(p, X13, Some(reg(k(o(2)))));
            }
            // Of four: `RESULT`, a constant, `REGj` and `REGk`.
            "prim4imm" => {
                let p = k(o(0));
                if !fixpt_runtime::PRIMITIVES.get(p).is_some_and(|d| fixpt_runtime::never_collects(d.name)) {
                    return Err(format!("`{name}` of primitive {p}, which may collect"));
                }
                let v = o(1);
                if v.is_fixnum() || v.raw() & 7 == 3 {
                    a.es(&mov_imm64(X13, v.raw()));
                } else {
                    a.cell(X13, f(1), fields);
                }
                a.pure_call4(p, X13, reg(k(o(2))), reg(k(o(3))));
            }
            "field" => {
                a.field_of(RESULT, RESULT, k(o(0)));
            }
            "setfield" => {
                a.e(mov(X11, RESULT));
                let off = field_off(k(o(0)));
                if off >= -256 {
                    a.e(stur(reg(k(o(1))), X11, off));
                    a.es(&barrier(X11, off, reg(k(o(1))), ST, super::barrier_at(), X13, X16, 17));
                } else {
                    a.sub_const(X16, X11, -off as u64);
                    a.e(str(reg(k(o(1))), X16, 0));
                    a.es(&barrier(X16, 0, reg(k(o(1))), ST, super::barrier_at(), X16, X13, 17));
                }
            }
            "prim" | "lambda" | "cellular" => {
                let (count, routine_n, at) = match name {
                    "prim" => (k(o(1)), const { routine("prim") }, f(0)),
                    // The routine its closure is made by, `closure` or
                    // `nclosure`, which only the call-out does.
                    "lambda" => (k(o(1)), k(o(2)) as u64, f(0)),
                    _ => (k(o(1)), k(o(0)) as u64, WORD_CELL0 + next),
                };
                // Some are done here, when they can be: the call-out is then
                // only the way for what cannot (a full heap, an index out of
                // range, which it reports).
                let slow = a.label();
                let done = a.label();
                let inline = match (name, count) {
                    ("cellular", 2) if ROUTINES[k(o(0))].0 == "cons" => Some("cons"),
                    ("cellular", 2) if ROUTINES[k(o(0))].0 == "field@" => Some("field@"),
                    ("prim", 1) if prim_named(k(o(0)), "string-length") => Some("string-length"),
                    ("prim", 2) if prim_named(k(o(0)), "string-ref") => Some("string-ref"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-utf8-length") => Some("utf8-length"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-utf8-byte-length") => Some("utf8-byte-length"),
                    ("prim", 2) if prim_named(k(o(0)), "%fx26-utf8-ref") => Some("utf8-ref"),
                    ("prim", 2) if prim_named(k(o(0)), "%fx26-utf8-next") => Some("utf8-next"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-bytes-length") => Some("bytes-length"),
                    ("prim", 2) if prim_named(k(o(0)), "%fx26-bytes-u8-ref") => Some("bytes-u8-ref"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-str-length") => Some("str-length"),
                    ("prim", 2) if prim_named(k(o(0)), "%fx26-str-ref") => Some("str-ref"),
                    ("prim", 3) if prim_named(k(o(0)), "%region-cons") => Some("rcons"),
                    ("prim", 1) if prim_named(k(o(0)), "%bloblet-fields") => Some("fields"),
                    ("prim", 3) if prim_named(k(o(0)), "%bloblet-set!") => Some("field!"),
                    ("prim", 1) if prim_named(k(o(0)), "char-whitespace?") => Some("whitespace"),
                    ("prim", 1) if prim_named(k(o(0)), "char-numeric?") => Some("numeric"),
                    ("prim", 1) if prim_named(k(o(0)), "%symbol-hash") => Some("symbol-hash"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-fixnum?") => Some("fixnum?"),
                    ("prim", 1) if prim_named(k(o(0)), "char?") => Some("char?"),
                    ("prim", 1) if prim_named(k(o(0)), "boolean?") => Some("boolean?"),
                    ("prim", 1) if prim_named(k(o(0)), "symbol?") => Some("symbol?"),
                    ("prim", 1) if prim_named(k(o(0)), "string?") => Some("string?"),
                    ("prim", 1) if prim_named(k(o(0)), "pair?") => Some("pair?"),
                    ("prim", 2) if prim_named(k(o(0)), "%fx26-bitwise-and") => Some("bit-and"),
                    ("prim", 2) if prim_named(k(o(0)), "%fx26-bitwise-ior") => Some("bit-ior"),
                    ("prim", 2) if prim_named(k(o(0)), "%fx26-bitwise-xor") => Some("bit-xor"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-bitwise-not") => Some("bit-not"),
                    ("prim", 1) if prim_named(k(o(0)), "exact-integer?") => Some("exact-integer?"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-array?") => Some("array?"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-f32?") => Some("f32?"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-box?") => Some("box?"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-sum?") => Some("sum?"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-product?") => Some("product?"),
                    ("prim", 1) if prim_named(k(o(0)), "%fx26-procedure?") => Some("procedure?"),
                    ("prim", 2) if prim_named(k(o(0)), "%fx26-char-in?") => Some("char-in"),
                    ("prim", 2) if prim_named(k(o(0)), "string=?") => Some("string="),
                    ("prim", 2) if prim_named(k(o(0)), "modulo") => Some("modulo"),
                    ("prim", 1) if prim_named(k(o(0)), "%make-box") => Some("box"),
                    ("prim", 2) if prim_named(k(o(0)), "%region-new") => Some("rnew"),
                    ("prim", c) if c >= 2 && c <= REGS && prim_named(k(o(0)), "%region-closure") => Some("region-closure"),
                    ("prim", c) if c >= 1 && prim_named(k(o(0)), "%make-frozen") => Some("frozen"),
                    ("prim", c) if c >= 3 && prim_named(k(o(0)), "%region-make-frozen") => Some("region-frozen"),
                    ("prim", c) if c >= 1 && prim_named(k(o(0)), "%make-bloblet") => Some("bloblet"),
                    ("lambda", _) if routine_n == const { routine("closure") } => Some("closure"),
                    _ => None,
                };
                if let Some(what) = inline.filter(|_| count <= REGS) {
                    a.inline_op(what, count, f(0), fields, slow);
                    a.b(done);
                }
                a.bind(slow);
                if a.link.is_none() {
                    // A leaf's link, kept while it calls out (`relink`).
                    a.e(str(LR, ST, off(offset_of!(State, leaf_link))));
                }
                a.push_regs(count);
                a.r_callout(routine_n, at);
                resume[next] = a.here() as i64;
                a.resumed(fields);
                a.bind(done);
            }
            "invoke" | "tailinvoke" => {
                let tail = name == "tailinvoke";
                let count = k(o(0));
                let (cellular, native) = (a.label(), a.label());
                // The callee, its word, and the word's twin; or, its code in
                // the code area (`code_lo`), a native closure (`TODO.md`
                // §97), which the Rust machine calls. A callee whose type
                // says `cellular` is a cellular closure: not looked at.
                let typed = k(o(1)) == const { fixpt_heap::layout::regcode::conv("cellular") };
                a.e(mov(W, RESULT));
                a.e(mov(X11, W));
                a.e(ldur(X12, X11, field_off(CLOSURE_WORD)));
                if !typed {
                    a.e(ldr(X15, ST, off(offset_of!(State, code_lo))));
                    a.e(cmp(X12, X15));
                    a.b_cond(Cond::Hs, native);
                }
                a.e(mov(X11, X12));
                a.e(ldur(X10, X11, field_off(WORD_TWIN)));
                a.value(X15, Value::FALSE);
                a.e(cmp(X10, X15));
                a.b_cond(Cond::Eq, cellular);
                a.e(mov(X11, X10));
                // Its code, if compiled (its entry a code bloblet, which
                // runs at its reference plus `code_delta`).
                a.e(ldur(X15, X11, field_off(WORD_ENTRY)));
                a.e(tst_low(X15, 3));
                a.b_cond(Cond::Eq, cellular);
                // Register code: the arguments stay where they are. A call
                // pushes a return entry marked as one `blr` made (its `8k`
                // negated), so that the callee returns by `ret`, with the
                // value in `RESULT`. The entry is loaded last: making the
                // return entry may need X16 for a large offset.
                let back = a.label();
                if !tail {
                    a.ip_at(WORD_CELL0 + next);
                    a.push_return_marked();
                }
                a.e(ldr(X16, ST, off(offset_of!(State, code_delta))));
                a.e(add(X16, X15, X16));
                a.e(mov(CLO, W));
                a.e(mov(CUR, X10));
                if tail {
                    a.e(br(X16));
                } else {
                    // The instruction after the `blr` 8-aligned (words are).
                    if a.here() % 2 == 0 {
                        a.e(NOP);
                    }
                    a.e(blr(X16));
                    a.b(back);
                }
                // A native closure: the arguments and it on the data stack,
                // and the call's routine, which the Rust machine runs
                // (`control::run` declines it), returning the stack's way.
                a.bind(native);
                if !typed {
                    if a.link.is_none() {
                        a.e(str(LR, ST, off(offset_of!(State, leaf_link))));
                    }
                    if tail {
                        a.unmark_return();
                    }
                    a.push_regs(count);
                    a.e(str_pre(W, DSP, -8));
                    a.r_callout(if tail { const { routine("tailcall") } } else { const { routine("call") } }, f(0));
                }
                // Stack code: the arguments as its frame. It returns the
                // stack's way, so an entry this procedure was called with
                // by `blr` is unmarked first, in a tail call.
                a.bind(cellular);
                a.fuel();
                a.push_regs(count);
                a.ds_limit();
                a.rs_limit();
                if tail {
                    a.unmark_return();
                } else {
                    a.ip_at(WORD_CELL0 + next);
                    a.push_return();
                }
                if count == 0 {
                    a.e(sub_imm(FP, DSP, 8));
                } else {
                    a.e(add_imm(FP, DSP, 8 * (count as u32 - 1)));
                }
                a.e(mov(CLO, W));
                a.e(mov(CUR, X12));
                a.ip_at(WORD_CELL0);
                a.e(movz(X13, (8 * WORD_CELL0) as u32, 0));
                a.enter_cur(X13);
                if !tail {
                    // Returned to the stack's way (the resume table), the
                    // value on the data stack; or by `ret`, in `RESULT`. The
                    // native closure's call-out (`call`) reads one operand,
                    // the count, and returns to the cell after it, the
                    // convention's: the same point.
                    resume[next] = a.here() as i64;
                    resume[next - 1] = a.here() as i64;
                    a.e(ldr_post(RESULT, DSP, 8));
                    a.bind(back);
                    a.pool(fields);
                    a.relink();
                }
            }
            // A call of the procedure itself: its closure is the one running
            // and its word this one, so a `bl` to this word's own entry, as
            // `invoke` calls register code, with the same resume points.
            "invokeself" => {
                let back = a.label();
                a.ip_at(WORD_CELL0 + next);
                a.push_return_marked();
                if a.here() % 2 == 0 {
                    a.e(NOP);
                }
                a.bl_to(entry);
                a.b(back);
                resume[next] = a.here() as i64;
                a.e(ldr_post(RESULT, DSP, 8));
                a.bind(back);
                a.pool(fields);
                a.relink();
            }
            // To an entry a `blr` pushed: the caller's registers from it,
            // and back to the link. By `br`, not `ret`: `ret` is predicted
            // from the processor's stack of return addresses, which a deep
            // recursion (a `map` of a long list) overflows, and then nearly
            // every return mispredicts (`docs/performance.md`). To any other
            // entry, the stack's way.
            "return" => {
                let stack = a.label();
                a.e(ldr(X13, RSP, 8));
                a.e(cmp_imm(X13, 0));
                a.b_cond(Cond::Ge, stack);
                a.e(ldp_post(CUR, X13, RSP, 16));
                a.e(ldp_post(X14, CLO, RSP, 16));
                a.fp_decode(X14);
                a.e(br(LR));
                a.bind(stack);
                a.e(str_pre(RESULT, DSP, -8));
                a.pop_return_of(true);
            }
            "branch" | "branchf" | "brancht" => {
                let to = (i as i64 + 2 + o(0).as_fixnum()) as usize;
                if name != "branch" {
                    a.value(X16, Value::FALSE);
                    a.e(cmp(RESULT, X16));
                    a.b_cond(if name == "branchf" { Cond::Eq } else { Cond::Ne }, labels[to]);
                } else {
                    // A loop's poll keeps what the loop's head reads; its
                    // resume point the branch's operand, where nothing
                    // returns.
                    if to <= i {
                        a.poll_regs(live[to], f(0), fields, &mut resume_at);
                    }
                    a.b(labels[to]);
                }
            }
            // How many times the global has been written, against how many
            // when this code was compiled.
            "global-guard" => {
                let to = (i as i64 + 4 + o(2).as_fixnum()) as usize;
                a.cell(X16, f(0), fields);
                a.e(ldur(X11, X16, field_off(GLOBAL_WRITES)));
                a.es(&mov_imm64(X16, o(1).raw()));
                a.e(cmp(X11, X16));
                a.b_cond(Cond::Ne, labels[to]);
            }
            other => return Err(format!("`{other}` in register code")),
        }
        i = next;
    }
    a.bind(labels[cells.len()]);
    // Out of the way of the code that runs: the polls' ways out and back,
    // the traps, and a jump to the machine's exit, which may be too far for
    // a conditional branch.
    a.flush_polls();
    a.flush_stubs();
    a.bind(near_exit);
    a.b(far_exit);
    a.exit_common = far_exit;
    // The machine's common trap and exit, through the state, as a word's
    // (`assemble_word`): no branch leaves this code.
    let [tc, ec] = [a.trap_common, a.exit_common];
    a.bind(tc);
    a.e(ldr(X16, ST, off(offset_of!(State, trap))));
    a.e(br(X16));
    a.bind(ec);
    a.e(ldr(X16, ST, off(offset_of!(State, exit))));
    a.e(br(X16));
    let _ = (far, far_exit, starts, REGS);
    if !long && !a.branches_fit() {
        return assemble_register_word_as(heap, rw, far, true);
    }
    for (f, l) in resume_at {
        resume[f - WORD_CELL0] = a.label_at(l).expect("bound");
    }
    Ok((a.finish(), resume))
}

/// With `FIXPT_REGCODE_DUMP=file`, each register word's machine code is
/// appended to `file`, for looking at: a line of its name and where it
/// starts in the code space, then its instructions, one to a line, as
/// `.inst` directives an assembler takes back.
fn dump(heap: &Heap, rw: Value, at: usize, code: &[u32]) {
    let Ok(file) = std::env::var("FIXPT_REGCODE_DUMP") else { return };
    let name = heap.symbol_name(heap.bloblet_slot(rw, WORD_NAME));
    let mut text = format!("// {name} at {at:#x}\n");
    for w in code {
        text.push_str(&format!("  .inst {w:#010x}\n"));
    }
    use std::io::Write;
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(file) {
        let _ = f.write_all(text.as_bytes());
    }
}

/// The entry a stack-code caller takes into a word with register code: the
/// `n` arguments from its frame into registers, the frame dropped, and on
/// to the register word's code, its entry.
pub fn assemble_adapter(n: usize) -> Vec<u32> {
    let mut a = Asm::new();
    a.in_regcode = true;
    for i in 0..n {
        a.e(ldur(reg(i + 1), FP, -8 * i as i64));
    }
    a.e(add_imm(DSP, FP, 8));
    a.e(mov(X11, CUR));
    a.e(ldur(CUR, X11, field_off(WORD_TWIN)));
    a.e(ldur(X16, CUR, field_off(WORD_ENTRY)));
    a.e(ldr(X10, ST, off(offset_of!(State, code_delta))));
    a.e(add(X16, X16, X10));
    // No `blr` made this call: the link the callee keeps is a fixnum, 0.
    a.e(mov(LR, XZR));
    a.e(br(X16));
    a.finish()
}

/// What the compiler of register code written in FX-26
/// (`native-arm64-regs.fx`) knows of this one beyond `native-layout.fx`
/// and `layout.fx`: its registers, the state's fields it uses, the
/// instructions' operand counts, the primitives it names, and the kinds
/// its shape tests take, as `x64::fx26_regs_module` says them of
/// x86_64's. Generated, as those are; `FIXPT_BLESS=1 cargo test -p
/// fixpt-fx26 --test layout` rewrites the file.
pub fn fx26_regs_module() -> String {
    use fixpt_heap::value::TAG_HEADER;
    let mut out = String::new();
    for line in [
        "Generated by `fixpt_native::cellular::fx26_regs_module` from the arm64",
        "machine's register code; `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test",
        "layout` rewrites it. A module file, which the conductor loads (`TODO.md` §68).",
    ] {
        out.push_str(&format!(";;; {line}\n"));
    }
    out.push('\n');
    let mut c = |name: &str, v: i64, what: &str| out.push_str(&format!("(define {name} int {v})  ; {what}\n"));
    for (name, r) in [("a-result", RESULT), ("a-x12", X12), ("a-lr", LR), ("a-xzr", XZR), ("a-sp", SP)] {
        c(name, r as i64, "a register");
    }
    for (name, o) in [
        ("a-st-leaf-link", offset_of!(State, leaf_link)), ("a-st-pure", offset_of!(State, pure)), ("a-st-top", offset_of!(State, top)),
        ("a-st-alloc-limit", offset_of!(State, alloc_limit)), ("a-st-words", offset_of!(State, words)),
        ("a-st-regions", offset_of!(State, regions)), ("a-st-reserve", offset_of!(State, reserve)),
    ] {
        c(name, o as i64, "a State field's offset");
    }
    for (name, v) in [("a-null", Value::NULL), ("a-unspecified", Value::UNSPECIFIED), ("a-char0", Value::char('\0')), ("a-f32-0", Value::f32(0.0))] {
        c(name, v.raw() as i64, "a Value's bits");
    }
    c("a-tag-header", TAG_HEADER as i64, "a tag");
    c("a-kind-extension", fixpt_heap::layout::KIND_EXTENSION as i64, "a header's kind when F is in an extension word");
    c("a-region-slots", fixpt_heap::heap::REGION_SLOTS as i64, "regions with a slot in the heap's table");
    c("a-regs", REGS as i64, "registers of register code");
    c("a-trap-prim", Trap::Prim(String::new()).code().0 as i64, "a trap's code");
    out.push_str(&super::x64::fx26_regs_tables("a-"));
    out
}

impl NativeMachine {
    /// Compile `word`'s register code, if it has some and it is not yet
    /// compiled: the register word's code its entry, and `word` entered
    /// through an adapter to it. Whether it did.
    pub fn compile_register_word(&mut self, heap: &mut Heap, word: Value) -> Result<bool, String> {
        // Its phase (`TODO.md` §252).
        let _phase = fixpt_memmgmt::phases::enter("rust-compile");
        let rw = heap.bloblet_slot(word, WORD_TWIN);
        if !heap.is_register_word(rw) || heap.word_code(rw).is_some() {
            return Ok(false);
        }
        // A variadic procedure's register code (`vargs`) is for native code,
        // which passes the count in a register; here, its stack code, which
        // finds the count from its frame.
        if heap.bloblet_slot(rw, WORD_CELL0).as_fixnum() as usize == const { fixpt_heap::layout::regcode::op("vargs") } {
            self.compile_word(heap, word)?;
            return Ok(true);
        }
        let x86 = cfg!(target_arch = "x86_64");
        if x86 {
            let (code, resume) = super::x64::assemble_register_word(heap, rw)?;
            self.install_bytes(heap, rw, &code, &resume)?;
            if let Some(c) = heap.word_code(rw) {
                super::x64::dump(heap, rw, heap.code_exec_address(c), &code);
            }
        } else {
            let (code, resume) = assemble_register_word(heap, rw, [0, 0])?;
            self.install(heap, rw, &code, &resume)?;
            if let Some(c) = heap.word_code(rw) {
                dump(heap, rw, heap.code_exec_address(c), &code);
            }
        }
        let n = heap.bloblet_slot(rw, WORD_CELL0 + 1).as_fixnum() as usize;
        // Past `REGS` arguments stack code runs the word as stack code:
        // entering register code, it would have to make a list of the rest.
        if n > REGS {
            self.compile_word(heap, word)?;
            return Ok(true);
        }
        let cells = heap.bloblet_count_from(word, WORD_CELL0);
        let mut starts = vec![-1i64; cells];
        starts[0] = 0;
        if x86 {
            self.install_bytes(heap, word, &super::x64::assemble_adapter(n), &starts)?;
        } else {
            self.install(heap, word, &assemble_adapter(n), &starts)?;
        }
        Ok(true)
    }
}
