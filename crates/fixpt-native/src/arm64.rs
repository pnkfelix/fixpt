//! An arm64 encoder: only the instructions the native core uses, each one a
//! function returning its 32-bit word. Registers are numbered 0–30; 31 is
//! `sp` or `xzr`, as the instruction takes it.
//!
//! Every encoding is checked against the system assembler in
//! `tests/arm64.rs`, one instruction at a time. So this is the stage-0 oracle
//! for an encoder written in FX-26 later, and it answers to `as` now.

pub type Reg = u32;

pub mod disasm;

pub const SP: Reg = 31;
pub const XZR: Reg = 31;

/// Condition codes, for `b.cond` and `csel`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Cond {
    Eq = 0,
    Ne = 1,
    /// Unsigned ≥.
    Hs = 2,
    /// Unsigned <.
    Lo = 3,
    /// Negative: after `fcmp`, less than (false when unordered).
    Mi = 4,
    Vs = 6,
    Vc = 7,
    /// Unsigned >.
    Hi = 8,
    /// Unsigned ≤.
    Ls = 9,
    Lt = 11,
    Ge = 10,
    Gt = 12,
    Le = 13,
}

impl Cond {
    /// The condition that holds where this one does not. (`Mi`'s, `pl`,
    /// is not one of these.)
    pub fn not(self) -> Cond {
        match self {
            Cond::Eq => Cond::Ne,
            Cond::Ne => Cond::Eq,
            Cond::Hs => Cond::Lo,
            Cond::Lo => Cond::Hs,
            Cond::Vs => Cond::Vc,
            Cond::Vc => Cond::Vs,
            Cond::Hi => Cond::Ls,
            Cond::Ls => Cond::Hi,
            Cond::Lt => Cond::Ge,
            Cond::Ge => Cond::Lt,
            Cond::Gt => Cond::Le,
            Cond::Le => Cond::Gt,
            Cond::Mi => panic!("no `pl` here"),
        }
    }
}

fn r(x: Reg) -> u32 {
    debug_assert!(x <= 31, "no register x{x}");
    x
}

fn simm(v: i64, bits: u32) -> u32 {
    let lo = -(1i64 << (bits - 1));
    let hi = (1i64 << (bits - 1)) - 1;
    assert!(v >= lo && v <= hi, "{v} does not fit {bits} signed bits");
    (v as u32) & ((1u32 << bits) - 1)
}

// ------------------------------------------------------------ loads, stores

/// `ldr xt, [xn], #imm` — load, then add `imm` to `xn`.
pub fn ldr_post(t: Reg, n: Reg, imm: i64) -> u32 {
    0xF840_0400 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `ldr xt, [xn, #imm]!` — add `imm` to `xn`, then load.
pub fn ldr_pre(t: Reg, n: Reg, imm: i64) -> u32 {
    0xF840_0C00 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `str xt, [xn], #imm`.
pub fn str_post(t: Reg, n: Reg, imm: i64) -> u32 {
    0xF800_0400 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `str xt, [xn, #imm]!`.
pub fn str_pre(t: Reg, n: Reg, imm: i64) -> u32 {
    0xF800_0C00 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `ldr xt, [xn, #off]`, `off` a multiple of 8 in 0..32768.
#[track_caller]
pub fn ldr(t: Reg, n: Reg, off: u32) -> u32 {
    assert!(off.is_multiple_of(8) && off < 32768, "ldr offset {off}");
    0xF940_0000 | (off / 8) << 10 | r(n) << 5 | r(t)
}
/// `str xt, [xn, #off]`.
#[track_caller]
pub fn str(t: Reg, n: Reg, off: u32) -> u32 {
    assert!(off.is_multiple_of(8) && off < 32768, "str offset {off}");
    0xF900_0000 | (off / 8) << 10 | r(n) << 5 | r(t)
}
/// `rev xd, xn`: its eight bytes reversed (a big-endian integer's).
pub fn rev(d: Reg, n: Reg) -> u32 {
    0xDAC0_0C00 | r(n) << 5 | r(d)
}
/// `ldur xt, [xn, #imm]` — any offset in −256..256.
pub fn ldur(t: Reg, n: Reg, imm: i64) -> u32 {
    0xF840_0000 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `ldur wt, [xn, #imm]`: 32 bits, zero-extended into `xt`.
pub fn ldur_w(t: Reg, n: Reg, imm: i64) -> u32 {
    0xB840_0000 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `ldurh wt, [xn, #imm]`: 16 bits, zero-extended into `xt`.
pub fn ldurh(t: Reg, n: Reg, imm: i64) -> u32 {
    0x7840_0000 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `ldurb wt, [xn, #imm]`: a byte, zero-extended into `xt`.
pub fn ldurb(t: Reg, n: Reg, imm: i64) -> u32 {
    0x3840_0000 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `sturh wt, [xn, #imm]`: the low 16 bits.
pub fn sturh(t: Reg, n: Reg, imm: i64) -> u32 {
    0x7800_0000 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `sturb wt, [xn, #imm]`: the low byte.
pub fn sturb(t: Reg, n: Reg, imm: i64) -> u32 {
    0x3800_0000 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `stur wt, [xn, #imm]`: the low 32 bits.
pub fn stur_w(t: Reg, n: Reg, imm: i64) -> u32 {
    0xB800_0000 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `stur xt, [xn, #imm]`.
pub fn stur(t: Reg, n: Reg, imm: i64) -> u32 {
    0xF800_0000 | simm(imm, 9) << 12 | r(n) << 5 | r(t)
}
/// `ldr xt, <label>` — a literal load, `words` instructions from here.
pub fn ldr_lit(t: Reg, words: i64) -> u32 {
    0x5800_0000 | simm(words, 19) << 5 | r(t)
}
/// `ldr xt, [xn, xm]`.
pub fn ldr_reg(t: Reg, n: Reg, m: Reg) -> u32 {
    0xF860_6800 | r(m) << 16 | r(n) << 5 | r(t)
}
/// `ldr xt, [xn, xm, lsl #3]`: element `m` of 8-byte ones.
pub fn ldr_x8(t: Reg, n: Reg, m: Reg) -> u32 {
    0xF860_7800 | r(m) << 16 | r(n) << 5 | r(t)
}
/// `ldr wt, [xn, xm, lsl #2]`: element `m` of 4-byte ones, zero-extended.
pub fn ldr_w4(t: Reg, n: Reg, m: Reg) -> u32 {
    0xB860_7800 | r(m) << 16 | r(n) << 5 | r(t)
}
/// `ldrsw xt, [xn, xm, lsl #2]`: the same, sign-extended.
pub fn ldrsw_4(t: Reg, n: Reg, m: Reg) -> u32 {
    0xB8A0_7800 | r(m) << 16 | r(n) << 5 | r(t)
}
/// `str xt, [xn, xm, lsl #3]`.
pub fn str_x8(t: Reg, n: Reg, m: Reg) -> u32 {
    0xF820_7800 | r(m) << 16 | r(n) << 5 | r(t)
}
/// `str wt, [xn, xm, lsl #2]`.
pub fn str_w4(t: Reg, n: Reg, m: Reg) -> u32 {
    0xB820_7800 | r(m) << 16 | r(n) << 5 | r(t)
}
/// `stp xt, xt2, [xn, #imm]!`, `imm` a multiple of 8.
#[track_caller]
pub fn stp_pre(t: Reg, t2: Reg, n: Reg, imm: i64) -> u32 {
    assert!(imm % 8 == 0);
    0xA980_0000 | simm(imm / 8, 7) << 15 | r(t2) << 10 | r(n) << 5 | r(t)
}
/// `ldp xt, xt2, [xn], #imm`.
#[track_caller]
pub fn ldp_post(t: Reg, t2: Reg, n: Reg, imm: i64) -> u32 {
    assert!(imm % 8 == 0);
    0xA8C0_0000 | simm(imm / 8, 7) << 15 | r(t2) << 10 | r(n) << 5 | r(t)
}
/// `stp xt, xt2, [xn, #imm]`.
#[track_caller]
pub fn stp(t: Reg, t2: Reg, n: Reg, imm: i64) -> u32 {
    assert!(imm % 8 == 0);
    0xA900_0000 | simm(imm / 8, 7) << 15 | r(t2) << 10 | r(n) << 5 | r(t)
}
/// `ldp xt, xt2, [xn, #imm]`.
#[track_caller]
pub fn ldp(t: Reg, t2: Reg, n: Reg, imm: i64) -> u32 {
    assert!(imm % 8 == 0);
    0xA940_0000 | simm(imm / 8, 7) << 15 | r(t2) << 10 | r(n) << 5 | r(t)
}

// --------------------------------------------------------------- arithmetic

/// `add xd, xn, #imm` (0..4096).
#[track_caller]
pub fn add_imm(d: Reg, n: Reg, imm: u32) -> u32 {
    assert!(imm < 4096);
    0x9100_0000 | imm << 10 | r(n) << 5 | r(d)
}
/// `add xd, xn, #imm, lsl #12` (0..4096): `imm` 4 KB pages.
#[track_caller]
pub fn add_imm_pages(d: Reg, n: Reg, imm: u32) -> u32 {
    assert!(imm < 4096);
    0x9140_0000 | imm << 10 | r(n) << 5 | r(d)
}
/// `sub xd, xn, #imm` (0..4096).
#[track_caller]
pub fn sub_imm(d: Reg, n: Reg, imm: u32) -> u32 {
    assert!(imm < 4096);
    0xD100_0000 | imm << 10 | r(n) << 5 | r(d)
}
/// `sub xd, xn, #imm, lsl #12` (0..4096): `imm` 4 KB pages.
#[track_caller]
pub fn sub_imm_pages(d: Reg, n: Reg, imm: u32) -> u32 {
    assert!(imm < 4096);
    0xD140_0000 | imm << 10 | r(n) << 5 | r(d)
}
/// `add xd, xn, xm`.
pub fn add(d: Reg, n: Reg, m: Reg) -> u32 {
    0x8B00_0000 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `add xd, xn, xm, lsl #s`.
#[track_caller]
pub fn add_lsl(d: Reg, n: Reg, m: Reg, s: u32) -> u32 {
    assert!(s < 64);
    0x8B00_0000 | r(m) << 16 | s << 10 | r(n) << 5 | r(d)
}
/// `sub xd, xn, xm`.
pub fn sub(d: Reg, n: Reg, m: Reg) -> u32 {
    0xCB00_0000 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `adds xd, xn, xm`: add, setting the flags (`vs` on signed overflow).
pub fn adds(d: Reg, n: Reg, m: Reg) -> u32 {
    0xAB00_0000 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `subs xd, xn, xm`.
pub fn subs(d: Reg, n: Reg, m: Reg) -> u32 {
    0xEB00_0000 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `subs xd, xn, #imm` (0..4096).
#[track_caller]
pub fn subs_imm(d: Reg, n: Reg, imm: u32) -> u32 {
    assert!(imm < 4096);
    0xF100_0000 | imm << 10 | r(n) << 5 | r(d)
}
/// `cmp sp, xm`: the stack pointer against a register (the extended
/// register form, which alone takes `sp`).
pub fn cmp_sp(m: Reg) -> u32 {
    0xEB20_63FF | r(m) << 16
}
/// `adds xd, xn, #imm`.
#[track_caller]
pub fn adds_imm(d: Reg, n: Reg, imm: u32) -> u32 {
    assert!(imm < 4096);
    0xB100_0000 | imm << 10 | r(n) << 5 | r(d)
}
/// `orr xd, xn, xm`.
pub fn orr(d: Reg, n: Reg, m: Reg) -> u32 {
    0xAA00_0000 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `and xd, xn, #(2^bits - 1)`: the low `bits` bits (1..64).
#[track_caller]
pub fn and_low(d: Reg, n: Reg, bits: u32) -> u32 {
    assert!((1..64).contains(&bits));
    0x9240_0000 | (bits - 1) << 10 | r(n) << 5 | r(d)
}
/// `tst xn, #(2^bits - 1)`: are the low `bits` bits all zero?
#[track_caller]
pub fn tst_low(n: Reg, bits: u32) -> u32 {
    assert!((1..64).contains(&bits));
    0xF240_001F | (bits - 1) << 10 | r(n) << 5
}
/// `ubfx xd, xn, #lsb, #width`: an unsigned bit field.
#[track_caller]
pub fn ubfx(d: Reg, n: Reg, lsb: u32, width: u32) -> u32 {
    assert!(lsb < 64 && width >= 1 && lsb + width <= 64);
    0xD340_0000 | lsb << 16 | (lsb + width - 1) << 10 | r(n) << 5 | r(d)
}
/// `asr xd, xn, #s`: shift right, keeping the sign.
#[track_caller]
pub fn asr_imm(d: Reg, n: Reg, s: u32) -> u32 {
    assert!(s < 64);
    0x9340_FC00 | s << 16 | r(n) << 5 | r(d)
}
/// `cmp xn, #imm` (0..4096).
#[track_caller]
pub fn cmp_imm(n: Reg, imm: u32) -> u32 {
    assert!(imm < 4096);
    0xF100_001F | imm << 10 | r(n) << 5
}
/// `cmp xn, xm`.
pub fn cmp(n: Reg, m: Reg) -> u32 {
    0xEB00_001F | r(m) << 16 | r(n) << 5
}
/// `csel xd, xn, xm, cond`.
pub fn csel(d: Reg, n: Reg, m: Reg, c: Cond) -> u32 {
    0x9A80_0000 | r(m) << 16 | (c as u32) << 12 | r(n) << 5 | r(d)
}
/// `mov xd, xm` (`orr xd, xzr, xm`).
pub fn mov(d: Reg, m: Reg) -> u32 {
    0xAA00_03E0 | r(m) << 16 | r(d)
}
/// `movz xd, #imm16, lsl #(16 * hw)`.
#[track_caller]
pub fn movz(d: Reg, imm16: u32, hw: u32) -> u32 {
    assert!(imm16 < 1 << 16 && hw < 4);
    0xD280_0000 | hw << 21 | imm16 << 5 | r(d)
}
/// `movk xd, #imm16, lsl #(16 * hw)`.
#[track_caller]
pub fn movk(d: Reg, imm16: u32, hw: u32) -> u32 {
    assert!(imm16 < 1 << 16 && hw < 4);
    0xF280_0000 | hw << 21 | imm16 << 5 | r(d)
}
/// `lsr xd, xn, #s`.
#[track_caller]
pub fn lsr_imm(d: Reg, n: Reg, s: u32) -> u32 {
    assert!(s < 64);
    0xD340_FC00 | s << 16 | r(n) << 5 | r(d)
}
/// `strb wt, [xn]`.
pub fn strb(t: Reg, n: Reg) -> u32 {
    0x3900_0000 | r(n) << 5 | r(t)
}
/// The write barrier after a value is stored at `[obj, #off]`
/// (`docs/research/generational-gc.md`): that word's card marked, in the
/// card table whose biased address (`Heap::card_table_address`) is at
/// `[state, #cards]`. `t1` and `t2` are the caller's to lose; `obj` may be
/// one of them.
/// A card is 512 bytes: the byte for address `a` is the biased table's
/// address plus `a >> CARD_SHIFT` (`Heap::card_table_address`).
pub const CARD_SHIFT: u32 = 9;

pub fn card_mark(obj: Reg, off: i64, state: Reg, cards: u32, t1: Reg, t2: Reg) -> Vec<u32> {
    assert!(off.unsigned_abs() < 4096, "a field's offset in reach of one `add`");
    vec![
        if off < 0 { sub_imm(t1, obj, off.unsigned_abs() as u32) } else { add_imm(t1, obj, off as u32) },
        lsr_imm(t1, t1, CARD_SHIFT),
        ldr(t2, state, cards),
        add(t2, t2, t1),
        movz(t1, 1, 0),
        strb(t1, t2),
    ]
}
/// `ldrb wt, [xn]`.
pub fn ldrb(t: Reg, n: Reg) -> u32 {
    0x3940_0000 | r(n) << 5 | r(t)
}
/// `add xd, xn, xm, lsr #s`.
pub fn add_lsr(d: Reg, n: Reg, m: Reg, s: u32) -> u32 {
    assert!(s < 64);
    0x8B40_0000 | r(m) << 16 | s << 10 | r(n) << 5 | r(d)
}

/// Where the write barrier finds what it reads of its machine's state,
/// each a byte offset from the state's register (`TODO.md` §276): the
/// generation table and the card table, biased; the heap's store,
/// `barrier_store`, and the heap it is given; the allocation limit.
#[derive(Clone, Copy, Debug)]
pub struct Barrier {
    pub gens: u32,
    pub cards: u32,
    pub call: u32,
    pub heap: u32,
    pub limit: u32,
}

/// How many words [`barrier`] is: its jumps' offsets are fixed by it, so
/// that `arm-barrier` writes them as numbers.
pub const BARRIER_WORDS: usize = 52;

/// The write barrier after `v` is stored at `[obj, #off]` (`TODO.md`
/// §276), as `x86_64::stored`'s test, `Heap::barrier_needs_heap`'s: the
/// place young, nothing; `v` no reference, or no younger than the place,
/// nothing; `v` young and the place's card dirty already, nothing; else
/// the heap stores it again, marking and counting as `Heap::set_slot` does
/// (`barrier_store`, `Heap::store_at_address`), every register `x0`–`x17`
/// and the link kept around the call, the allocation limit it gives written
/// back (0 when the remembered set's budget is spent). A place's generation
/// is its address's `>> 30`, through the biased table at `[state, #gens]`;
/// its card the address's `>> CARD_SHIFT`. `t1`, `t2` and `t3` are the
/// caller's to lose, apart, none `v`, `state` or `x0`; `obj` may be one of
/// them. The condition flags are lost. The floating-point registers are
/// not kept around the call (`barrier_store` may use any): no compiler
/// keeps a value in one across an operation, raw `f64`s operated on in
/// `d16` and `d17` from and into general registers within one (`direct.rs`;
/// FX-26's `native-direct-arm64-raw.fx`, the same). A compiler that kept
/// one there across a store would have the barrier keep them too.
pub fn barrier(obj: Reg, off: i64, v: Reg, state: Reg, at: Barrier, t1: Reg, t2: Reg, t3: Reg) -> Vec<u32> {
    assert!(off.unsigned_abs() < 4096, "a field's offset in reach of one `add`");
    assert!([t1, t2, t3].iter().all(|t| ![v, state, 0].contains(t)) && t1 != t2 && t1 != t3 && t2 != t3, "the barrier's scratch registers apart");
    let gen_of = |d: Reg, of: Reg| [ldr(d, state, at.gens), add_lsr(d, d, of, 30), ldrb(d, d), ubfx(d, d, 0, 7)];
    let (vgen, slow, done) = (14i64, 25i64, BARRIER_WORDS as i64);
    let mut out = vec![if off < 0 { sub_imm(t1, obj, off.unsigned_abs() as u32) } else { add_imm(t1, obj, off as u32) }];
    // The place's generation: young, nothing to do.
    out.extend(gen_of(t2, t1));
    out.push(cbz(t2, done - 5));
    // The value's tag: a pair or a bloblet, its address its generation's;
    // a suffix ref, its owner's, which the heap finds; else no reference.
    out.push(ubfx(t3, v, 0, 3));
    out.push(cmp_imm(t3, fixpt_heap::value::TAG_PAIR as u32));
    out.push(b_cond(Cond::Eq, vgen - 8));
    out.push(cmp_imm(t3, fixpt_heap::value::TAG_BLOBLET as u32));
    out.push(b_cond(Cond::Eq, vgen - 10));
    out.push(cmp_imm(t3, fixpt_heap::value::TAG_SUFFIX_REF as u32));
    out.push(b_cond(Cond::Ne, done - 12));
    out.push(b(slow - 13));
    // No younger than the place: nothing. Not young: the heap's.
    out.extend(gen_of(t3, v));
    out.push(cmp(t2, t3));
    out.push(b_cond(Cond::Ls, done - 19));
    out.push(cbnz(t3, slow - 20));
    // Young: the place's card dirty already, nothing more.
    out.extend([ldr(t3, state, at.cards), add_lsr(t3, t3, t1, CARD_SHIFT), ldrb(t3, t3)]);
    out.push(cbnz(t3, done - 24));
    // The heap's: `x0`–`x17` and the link kept, in pairs, so that the stack
    // stays aligned; `v` and the place given through `x0`, kept already.
    assert_eq!(out.len() as i64, slow);
    const PAIRS: [(Reg, Reg); 10] = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15), (16, 17), (30, 31)];
    out.extend(PAIRS.iter().map(|&(a, c)| stp_pre(a, c, SP, -16)));
    out.extend([mov(0, v), mov(1, t1), mov(2, 0), ldr(0, state, at.heap), ldr(16, state, at.call), blr(16), str(0, state, at.limit)]);
    out.extend(PAIRS.iter().rev().map(|&(a, c)| ldp_post(a, c, SP, 16)));
    assert_eq!(out.len(), BARRIER_WORDS);
    out
}

/// Load any 64-bit constant: `movz` then as many `movk`s as needed.
pub fn mov_imm64(d: Reg, v: u64) -> Vec<u32> {
    let mut out = vec![movz(d, (v & 0xffff) as u32, 0)];
    for hw in 1..4 {
        let part = ((v >> (16 * hw)) & 0xffff) as u32;
        if part != 0 {
            out.push(movk(d, part, hw));
        }
    }
    out
}

// ------------------------------------------------------------------ control

/// `b` by `words` instructions (signed, 26 bits).
pub fn b(words: i64) -> u32 {
    0x1400_0000 | simm(words, 26)
}
/// `bl` by `words` instructions.
pub fn bl(words: i64) -> u32 {
    0x9400_0000 | simm(words, 26)
}
/// `b.cond` by `words` instructions (signed, 19 bits).
pub fn b_cond(c: Cond, words: i64) -> u32 {
    0x5400_0000 | simm(words, 19) << 5 | c as u32
}
/// `cbz xt` by `words` instructions.
pub fn cbz(t: Reg, words: i64) -> u32 {
    0xB400_0000 | simm(words, 19) << 5 | r(t)
}
/// `cbnz xt` by `words` instructions.
pub fn cbnz(t: Reg, words: i64) -> u32 {
    0xB500_0000 | simm(words, 19) << 5 | r(t)
}
/// `adr xd`: the address `words` instructions from here (signed, 19 bits
/// of words; the low two bits of the byte offset are always zero).
pub fn adr(d: Reg, words: i64) -> u32 {
    let bytes = simm(words * 4, 21);
    0x1000_0000 | (bytes & 3) << 29 | (bytes >> 2) << 5 | r(d)
}
/// `br xn`.
pub fn br(n: Reg) -> u32 {
    0xD61F_0000 | r(n) << 5
}
/// `blr xn`.
pub fn blr(n: Reg) -> u32 {
    0xD63F_0000 | r(n) << 5
}
/// `nop`.
pub const NOP: u32 = 0xD503_201F;

/// `sdiv xd, xn, xm`: `n / m`, rounded toward zero.
pub fn sdiv(d: Reg, n: Reg, m: Reg) -> u32 {
    0x9AC0_0C00 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `msub xd, xn, xm, xa`: `a − n × m`.
pub fn msub(d: Reg, n: Reg, m: Reg, a: Reg) -> u32 {
    0x9B00_8000 | r(m) << 16 | r(a) << 10 | r(n) << 5 | r(d)
}
/// `eor xd, xn, xm`.
pub fn eor(d: Reg, n: Reg, m: Reg) -> u32 {
    0xCA00_0000 | r(m) << 16 | r(n) << 5 | r(d)
}

/// `udiv xd, xn, xm`: `n / m`, unsigned.
pub fn udiv(d: Reg, n: Reg, m: Reg) -> u32 {
    0x9AC0_0800 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `mul xd, xn, xm`: the low 64 bits of `n × m`.
pub fn mul(d: Reg, n: Reg, m: Reg) -> u32 {
    0x9B00_7C00 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `smulh xd, xn, xm`: the high 64 bits of the signed `n × m`.
pub fn smulh(d: Reg, n: Reg, m: Reg) -> u32 {
    0x9B40_7C00 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `and xd, xn, xm`.
pub fn and(d: Reg, n: Reg, m: Reg) -> u32 {
    0x8A00_0000 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `and xd, xn, #mask`, the mask `width` ones from bit `lsb` (a run that
/// does not wrap, and is not all 64).
#[track_caller]
pub fn and_bits(d: Reg, n: Reg, lsb: u32, width: u32) -> u32 {
    assert!(width >= 1 && lsb + width <= 64 && width < 64);
    0x9240_0000 | ((64 - lsb) % 64) << 16 | (width - 1) << 10 | r(n) << 5 | r(d)
}
/// `lsl xd, xn, #s`.
#[track_caller]
pub fn lsl_imm(d: Reg, n: Reg, s: u32) -> u32 {
    assert!(s < 64);
    0xD340_0000 | ((64 - s) % 64) << 16 | (63 - s) << 10 | r(n) << 5 | r(d)
}
/// `lslv xd, xn, xm`: shift left by `m` modulo 64.
pub fn lslv(d: Reg, n: Reg, m: Reg) -> u32 {
    0x9AC0_2000 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `lsrv xd, xn, xm`.
pub fn lsrv(d: Reg, n: Reg, m: Reg) -> u32 {
    0x9AC0_2400 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `asrv xd, xn, xm`.
pub fn asrv(d: Reg, n: Reg, m: Reg) -> u32 {
    0x9AC0_2800 | r(m) << 16 | r(n) << 5 | r(d)
}

// ------------------------------------------------------- floating point
// `d` registers are numbered as `x` ones; each takes a double.

/// `fmov dd, xn`: the bits, into a `d` register.
pub fn fmov_to_d(d: Reg, n: Reg) -> u32 {
    0x9E67_0000 | r(n) << 5 | r(d)
}
/// `fmov xd, dn`: the bits, out of a `d` register.
pub fn fmov_from_d(d: Reg, n: Reg) -> u32 {
    0x9E66_0000 | r(n) << 5 | r(d)
}
/// A double's two-operand operation, `op` one of `fadd`'s kin (bits 15..10).
fn fp2(op: u32, d: Reg, n: Reg, m: Reg) -> u32 {
    0x1E60_0800 | op << 12 | r(m) << 16 | r(n) << 5 | r(d)
}
/// `fadd dd, dn, dm`.
pub fn fadd(d: Reg, n: Reg, m: Reg) -> u32 {
    fp2(2, d, n, m)
}
/// `fsub dd, dn, dm`.
pub fn fsub(d: Reg, n: Reg, m: Reg) -> u32 {
    fp2(3, d, n, m)
}
/// `fmul dd, dn, dm`.
pub fn fmul(d: Reg, n: Reg, m: Reg) -> u32 {
    fp2(0, d, n, m)
}
/// `fdiv dd, dn, dm`.
pub fn fdiv(d: Reg, n: Reg, m: Reg) -> u32 {
    fp2(1, d, n, m)
}
/// A double's one-operand operation, `op` in bits 20..15.
fn fp1(op: u32, d: Reg, n: Reg) -> u32 {
    0x1E60_4000 | op << 15 | r(n) << 5 | r(d)
}
/// `fabs dd, dn`.
pub fn fabs(d: Reg, n: Reg) -> u32 {
    fp1(1, d, n)
}
/// `fneg dd, dn`.
pub fn fneg(d: Reg, n: Reg) -> u32 {
    fp1(2, d, n)
}
/// `fsqrt dd, dn`.
pub fn fsqrt(d: Reg, n: Reg) -> u32 {
    fp1(3, d, n)
}
/// `frintn dd, dn`: to the nearest, ties to even.
pub fn frintn(d: Reg, n: Reg) -> u32 {
    fp1(8, d, n)
}
/// `frintp dd, dn`: toward +∞.
pub fn frintp(d: Reg, n: Reg) -> u32 {
    fp1(9, d, n)
}
/// `frintm dd, dn`: toward −∞.
pub fn frintm(d: Reg, n: Reg) -> u32 {
    fp1(10, d, n)
}
/// `frintz dd, dn`: toward zero.
pub fn frintz(d: Reg, n: Reg) -> u32 {
    fp1(11, d, n)
}
/// `fcmp dn, dm`: unordered (a NaN) sets C and V, so `mi`, `ls`, `gt`, `ge`
/// and `eq` are all false then.
pub fn fcmp(n: Reg, m: Reg) -> u32 {
    0x1E60_2000 | r(m) << 16 | r(n) << 5
}
/// `scvtf dd, xn`: a signed integer, correctly rounded.
pub fn scvtf(d: Reg, n: Reg) -> u32 {
    0x9E62_0000 | r(n) << 5 | r(d)
}
/// `fcvtzs xd, dn`: toward zero, saturating.
pub fn fcvtzs(d: Reg, n: Reg) -> u32 {
    0x9E78_0000 | r(n) << 5 | r(d)
}

/// A double's floating-point instruction (`fadd`, `fsqrt`, `fcmp`, …) on
/// single precision instead: the `s` registers of the same numbers.
pub fn single(w: u32) -> u32 {
    w & !0x0040_0000
}
/// `fmov sd, wn`: 32 bits into an `s` register.
pub fn fmov_to_s(d: Reg, n: Reg) -> u32 {
    0x1E27_0000 | r(n) << 5 | r(d)
}
/// `fmov wd, sn`: 32 bits out of one, zero-extended.
pub fn fmov_from_s(d: Reg, n: Reg) -> u32 {
    0x1E26_0000 | r(n) << 5 | r(d)
}

/// `ret`.
pub fn ret() -> u32 {
    0xD65F_03C0
}

/// Instructions as the bytes that go in memory: little-endian words.
pub fn bytes(code: &[u32]) -> Vec<u8> {
    code.iter().flat_map(|w| w.to_le_bytes()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Encodings the system assembler gives (`as -arch arm64`), for the
    /// instructions the FX-26 encoder does not have, which its test covers.
    #[test]
    fn as_the_system_assembler_encodes_them() {
        assert_eq!(ldur_w(15, 14, 4), 0xb84041cf);
        assert_eq!(ldur_w(1, 2, -8), 0xb85f8041);
        assert_eq!(add_lsl(0, 16, 15, 8), 0x8b0f2200);
        assert_eq!(add_lsl(14, 11, 13, 2), 0x8b0d096e);
        assert_eq!(sdiv(0, 1, 2), 0x9ac20c20);
        assert_eq!(sdiv(13, 14, 15), 0x9acf0dcd);
        assert_eq!(msub(0, 1, 2, 3), 0x9b028c20);
        assert_eq!(msub(16, 13, 14, 15), 0x9b0ebdb0);
        assert_eq!(eor(0, 1, 2), 0xca020020);
        assert_eq!(eor(13, 14, 15), 0xca0f01cd);
        assert_eq!(udiv(0, 1, 2), 0x9ac20820);
        assert_eq!(udiv(13, 14, 15), 0x9acf09cd);
        assert_eq!(mul(0, 1, 2), 0x9b027c20);
        assert_eq!(mul(13, 14, 15), 0x9b0f7dcd);
        assert_eq!(smulh(0, 1, 2), 0x9b427c20);
        assert_eq!(smulh(13, 14, 15), 0x9b4f7dcd);
        assert_eq!(and(0, 1, 2), 0x8a020020);
        assert_eq!(and(13, 14, 15), 0x8a0f01cd);
        assert_eq!(and_bits(0, 1, 3, 32), 0x927d7c20);
        assert_eq!(and_bits(13, 14, 3, 61), 0x927df1cd);
        assert_eq!(lsl_imm(0, 1, 29), 0xd3638820);
        assert_eq!(lsl_imm(13, 14, 3), 0xd37df1cd);
        assert_eq!(lslv(0, 1, 2), 0x9ac22020);
        assert_eq!(lsrv(13, 14, 15), 0x9acf25cd);
        assert_eq!(asrv(0, 1, 2), 0x9ac22820);
        assert_eq!(fmov_to_d(16, 1), 0x9e670030);
        assert_eq!(fmov_from_d(0, 16), 0x9e660200);
        assert_eq!(fadd(16, 16, 17), 0x1e712a10);
        assert_eq!(fsub(16, 16, 17), 0x1e713a10);
        assert_eq!(fmul(16, 16, 17), 0x1e710a10);
        assert_eq!(fdiv(16, 16, 17), 0x1e711a10);
        assert_eq!(fabs(16, 16), 0x1e60c210);
        assert_eq!(fneg(16, 16), 0x1e614210);
        assert_eq!(fsqrt(16, 16), 0x1e61c210);
        assert_eq!(frintm(16, 16), 0x1e654210);
        assert_eq!(frintp(16, 16), 0x1e64c210);
        assert_eq!(frintz(16, 16), 0x1e65c210);
        assert_eq!(frintn(16, 16), 0x1e644210);
        assert_eq!(fcmp(16, 17), 0x1e712200);
        assert_eq!(scvtf(16, 13), 0x9e6201b0);
        assert_eq!(fcvtzs(13, 16), 0x9e78020d);
        assert_eq!(ldr_x8(13, 14, 15), 0xf86f79cd);
        assert_eq!(ldr_w4(13, 14, 15), 0xb86f79cd);
        assert_eq!(ldrsw_4(13, 14, 15), 0xb8af79cd);
        assert_eq!(str_x8(13, 14, 15), 0xf82f79cd);
        assert_eq!(str_w4(13, 14, 15), 0xb82f79cd);
        assert_eq!(fmov_to_s(16, 13), 0x1e2701b0);
        assert_eq!(fmov_from_s(13, 16), 0x1e26020d);
        assert_eq!(single(fadd(16, 16, 17)), 0x1e312a10);
        assert_eq!(single(fdiv(16, 16, 17)), 0x1e311a10);
        assert_eq!(single(fsqrt(16, 16)), 0x1e21c210);
        assert_eq!(single(frintn(16, 16)), 0x1e244210);
        assert_eq!(single(fcmp(16, 17)), 0x1e312200);
        assert_eq!(single(fneg(16, 16)), 0x1e214210);
    }
}
