//! Register code (PLAN.md 13h′) compiled to WebAssembly: the backend the
//! arm64 one (`cellular/regcode.rs`) is the model of, on the Rust cellular
//! machine's stacks rather than a native machine's.
//!
//! `RESULT` and `REG1`…`REG8` are locals; `REG0` is the closure (`CLO`).
//! Register code keeps the cellular machine's protocol between procedures:
//! a call pushes the arguments as a frame and a return entry (this word,
//! where to resume, the frame, the closure), so that stack code and
//! register code call each other, and the machine, a continuation or a
//! collector sees only what it sees of stack code. Within a procedure the
//! frame `save` makes is slots above the frame pointer.
//!
//! This machine cannot run register code itself, so what code would leave
//! to it is a call-out (`JIT_CALLOUT`): the registers still needed pushed,
//! the operands above them, and the machine runs the routine or primitive
//! as a cell would; then the code goes on at a point of its own, which `k`
//! names, its value and its registers popped. The same for a time slice's
//! end (`JIT_POLL`) and for a stack short of room (`JIT_GROW`). Each such
//! point is a key of the code's dispatch, past the word's cells for those
//! that are not a cell's (a routine's call-out returns to the cell after
//! its operands, as a cell does).
//!
//! A cellular word whose twin is register code is entered by that code
//! (`WasmJit::find`), at `WORD_CELL0`: its arguments, the frame, into
//! registers.

use super::*;
use fixpt_engine::cellular::CALLOUT_OVERFLOW;
use fixpt_heap::layout::cellular::{GLOBAL_WRITES, WORD_TWIN};
use fixpt_heap::layout::regcode::{OPS, REGS};

/// `RESULT`, and `REG1`…`REG8` after it: i64 locals after the others.
const RES: u32 = 16;

/// The locals of register code's function: the others, and these nine.
pub const LOCALS: [u8; 9] = [4, 7, 0x7f, 6, 0x7e, 2, 0x7f, 9, 0x7e];

/// The values above the data stack's top the code always has room for: a
/// call-out's registers and operands. More is a `JIT_GROW`.
const HEAD: i64 = 16;

/// The largest frame compiled.
const MAX_SAVE: usize = 1024;

/// `REGk`'s local: `REG0` is the closure.
fn reg(k: usize) -> u32 {
    if k == 0 { CLO } else { RES + k as u32 }
}

/// An instruction: where it starts in the cells, its name and its operands'
/// count.
struct Ins {
    at: usize,
    name: &'static str,
    n: usize,
}

fn decode(cells: &[u64]) -> Option<Vec<Ins>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < cells.len() {
        let op = fixnum(cells[i]).filter(|&o| o >= 0 && (o as usize) < OPS.len())?;
        let (name, n, _) = OPS[op as usize];
        if i + n >= cells.len() + usize::from(n == 0) {
            return None;
        }
        out.push(Ins { at: i, name, n });
        i += 1 + n;
    }
    Some(out)
}

/// Which registers each instruction may read before writing, as
/// `cellular::regcode::liveness` finds them: bit 0 `RESULT`, bit `k`
/// `REGk`; by cell.
fn liveness(cells: &[u64], ins: &[Ins]) -> Vec<u16> {
    let all_regs: u16 = 0b1_1111_1110;
    let upto = |n: usize| -> u16 { (1u16 << (n.min(REGS) + 1)) - 2 };
    let bit = |k: usize| -> u16 { if k == 0 || k > REGS { 0 } else { 1 << k } };
    const NONE: usize = usize::MAX;
    let info: Vec<(usize, u16, u16, usize, usize)> = ins
        .iter()
        .map(|x| {
            let i = x.at;
            let o = |j: usize| fixnum(cells[i + 1 + j]).unwrap_or(0) as usize;
            let (uses, defs): (u16, u16) = match x.name {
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
                "op2" | "prim2" | "setfield" => (1 | bit(o(1)), if x.name == "setfield" { 0 } else { 1 }),
                "prim3imm" => (1 | bit(o(2)), 1),
                "prim4imm" => (1 | bit(o(2)) | bit(o(3)), 1),
                "prim" | "lambda" | "cellular" => (upto(o(1)), 1 | all_regs),
                "invoke" | "invokeself" => (upto(o(0)) | if x.name == "invoke" { 1 } else { 0 }, 1 | all_regs),
                "tailinvoke" => (1 | upto(o(0)), 0),
                _ => (0, 0),
            };
            let next = i + 1 + x.n;
            let fall = if matches!(x.name, "return" | "tailinvoke" | "branch") { NONE } else { next };
            (i, uses, defs, fall, target(cells, x).unwrap_or(NONE))
        })
        .collect();
    let mut live = vec![0u16; cells.len() + 1];
    loop {
        let mut changed = false;
        for &(i, uses, defs, fall, jump) in info.iter().rev() {
            let at = |s: usize| if s == NONE { 0 } else { live[s] };
            let inn = uses | ((at(fall) | at(jump)) & !defs);
            if inn != live[i] {
                live[i] = inn;
                changed = true;
            }
        }
        if !changed {
            return live;
        }
    }
}

/// Where a branch goes, by cell.
fn target(cells: &[u64], x: &Ins) -> Option<usize> {
    let to = match x.name {
        "branch" | "branchf" | "brancht" => x.at as i64 + 2 + fixnum(cells[x.at + 1])?,
        "global-guard" => x.at as i64 + 4 + fixnum(cells[x.at + 3])?,
        _ => return None,
    };
    Some(to as usize)
}

/// The frame's size where each instruction starts, by cell: `save` the only
/// way to make one, in a procedure with none, and `pop` to leave it, so the
/// slots are a fixed distance above the frame pointer. `None` if register
/// code `cells` is not so, which these never are.
fn depths(cells: &[u64], ins: &[Ins]) -> Option<Vec<Option<usize>>> {
    let mut depth: Vec<Option<usize>> = vec![None; cells.len() + 1];
    let index: HashMap<usize, usize> = ins.iter().enumerate().map(|(j, x)| (x.at, j)).collect();
    depth[0] = Some(0);
    let mut work = vec![0usize];
    while let Some(j) = work.pop() {
        let x = &ins[j];
        let d = depth[x.at]?;
        let o = |k: usize| fixnum(cells[x.at + 1 + k]).filter(|&v| v >= 0).map(|v| v as usize);
        let out = match x.name {
            "save" if d == 0 => o(0).filter(|&m| m <= MAX_SAVE)?,
            "save" => return None,
            "pop" => d.checked_sub(o(0)?)?,
            "return" | "tailinvoke" if d != 0 => return None,
            "stack" | "setstk" if o(0)? >= d => return None,
            "load" | "store" if o(1)? >= d => return None,
            _ => d,
        };
        let next = x.at + 1 + x.n;
        let mut to = Vec::new();
        if !matches!(x.name, "return" | "tailinvoke" | "branch") {
            to.push(next);
        }
        to.extend(target(cells, x));
        for t in to {
            let &tj = index.get(&t)?;
            match depth[t] {
                Some(e) if e != out => return None,
                Some(_) => {}
                None => {
                    depth[t] = Some(out);
                    work.push(tj);
                }
            }
        }
    }
    Some(depth)
}

/// Whether register word `cells` is compiled, as [`function`] would: so
/// that its twin is entered by it.
pub fn eligible(cells: &[u64]) -> bool {
    check(cells).is_some()
}

/// The instructions, if all are compiled.
fn check(cells: &[u64]) -> Option<(Vec<Ins>, Vec<Option<usize>>)> {
    if cells.len() > MAX_CELLS {
        return None;
    }
    let ins = decode(cells)?;
    if ins.len() < 2 || ins[0].name != "args" {
        return None;
    }
    let o = |x: &Ins, j: usize| fixnum(cells[x.at + 1 + j]);
    let count = |v: Option<i64>| v.is_some_and(|n| (0..=REGS as i64).contains(&n));
    let reg_ok = |v: Option<i64>| count(v);
    let prim_pure = |p: Option<i64>| {
        p.and_then(|p| fixpt_runtime::PRIMITIVES.get(usize::try_from(p).ok()?)).is_some_and(|d| fixpt_runtime::never_collects(d.name))
    };
    let routine_named = |v: Option<i64>, names: &[&str]| v.is_some_and(|r| names.iter().any(|n| routine(n) as i64 == r));
    for x in &ins {
        let ok = match x.name {
            "args" => count(o(x, 0)),
            "const" | "global" | "setglbl" | "branch" | "branchf" | "brancht" | "return" => true,
            "reg" | "setreg" => reg_ok(o(x, 0)),
            "movereg" => reg_ok(o(x, 0)) && reg_ok(o(x, 1)) && o(x, 1) != Some(0),
            "lexical" | "save" | "pop" | "stack" | "setstk" | "field" => o(x, 0).is_some_and(|n| n >= 0),
            "load" | "store" => reg_ok(o(x, 0)) && o(x, 0) != Some(0) && o(x, 1).is_some_and(|n| n >= 0),
            "op1" => routine_named(o(x, 0), &["pair-car", "pair-cdr"]),
            "op2" | "op2imm" => {
                routine_named(o(x, 0), &["eq", "int-add", "int-sub", "int-less", "int-eq"]) && (x.name == "op2imm" || reg_ok(o(x, 1)))
            }
            "setfield" => o(x, 0).is_some_and(|n| n >= 2) && reg_ok(o(x, 1)),
            "prim1" | "prim2imm" => prim_pure(o(x, 0)),
            "prim2" => prim_pure(o(x, 0)) && reg_ok(o(x, 1)),
            "prim3imm" => prim_pure(o(x, 0)) && reg_ok(o(x, 2)),
            "prim4imm" => prim_pure(o(x, 0)) && reg_ok(o(x, 2)) && reg_ok(o(x, 3)),
            "prim" => o(x, 0).is_some_and(|p| p >= 0) && count(o(x, 1)),
            "lambda" => count(o(x, 1)) && routine_named(o(x, 2), &["closure", "nclosure"]),
            "cellular" => {
                count(o(x, 1))
                    && o(x, 0).is_some_and(|r| r > 0 && (r as usize) < PRIMITIVES && operands(ROUTINES[r as usize].0) == 0)
            }
            "invoke" | "tailinvoke" => count(o(x, 0)) && o(x, 1).is_some_and(|c| c >= 0),
            "invokeself" => count(o(x, 0)),
            "global-guard" => o(x, 1).is_some() && o(x, 2).is_some(),
            _ => false,
        };
        if !ok {
            return None;
        }
        // Every branch lands on an instruction.
        if let Some(t) = target(cells, x)
            && !ins.iter().any(|y| y.at == t)
        {
            return None;
        }
    }
    let depth = depths(cells, &ins)?;
    Some((ins, depth))
}

/// Where code goes in, by its key less `WORD_CELL0`.
#[derive(Clone, Copy, PartialEq)]
enum Entry {
    /// The cellular twin entered: its arguments into registers.
    Enter,
    /// Instruction `j` (by its index) begun again after a poll or a
    /// `JIT_GROW`, its live registers popped first.
    Restart(usize),
    /// Instruction `j`.
    Jump(usize),
    /// After instruction `j`'s call-out: its value, then its registers,
    /// popped.
    Resume(usize),
}

/// The function for register word `cells`, as [`super::function`] makes
/// one for a cellular word: `(func (param i32))` on a `JitFrame`.
pub fn function(cells: &[u64]) -> Option<Vec<u8>> {
    let (ins, _) = check(cells)?;
    let live = liveness(cells, &ins);
    let l = cells.len();
    let index: HashMap<usize, usize> = ins.iter().enumerate().map(|(j, x)| (x.at, j)).collect();
    let next = |j: usize| ins[j].at + 1 + ins[j].n;
    let at_of = |cell: usize| index[&cell];
    // Keys, less `WORD_CELL0`: the twin's entry 0; a resume point the cell
    // after the call-out's operands (or, for a call the machine made, after
    // its count, which its routine reads); a restart `l + 1` on; a jump
    // `2(l + 1)` on.
    let restart_key = |j: usize| WORD_CELL0 + l + 1 + j;
    let jump_key = |j: usize| WORD_CELL0 + 2 * (l + 1) + j;
    // Which instructions are begun again: a loop's head (a poll), the
    // first after `args` (the entry's poll), and a `save` (`JIT_GROW`).
    let mut restarts = vec![false; ins.len()];
    if ins.len() > 1 {
        restarts[1] = true;
    }
    for (j, x) in ins.iter().enumerate() {
        if let Some(t) = target(cells, x)
            && t <= x.at
        {
            restarts[at_of(t)] = true;
        }
        if x.name == "save" {
            restarts[j] = true;
        }
    }
    let resumes: Vec<bool> = ins
        .iter()
        .map(|x| {
            matches!(
                x.name,
                "setglbl"
                    | "op1"
                    | "op2"
                    | "op2imm"
                    | "setfield"
                    | "prim1"
                    | "prim2"
                    | "prim2imm"
                    | "prim3imm"
                    | "prim4imm"
                    | "prim"
                    | "lambda"
                    | "cellular"
                    | "invoke"
                    | "invokeself"
            )
        })
        .collect();
    let mut entries = vec![Entry::Enter];
    for j in 0..ins.len() {
        if restarts[j] {
            entries.push(Entry::Restart(j));
        }
        entries.push(Entry::Jump(j));
        if resumes[j] {
            entries.push(Entry::Resume(j));
        }
    }

    let recursive = ins.iter().any(|x| x.name == "invokeself");
    let mut b = Body { code: Vec::new(), depth: 0, out: 0, top: 0, fail: None };
    b.prologue();
    b.out = b.block(0x02);
    // Not at the twin's entry, and not register code: a cellular word this
    // code was linked to, returned to; the machine's.
    b.get(K).i32c(WORD_CELL0 as i64).op(0x47);
    b.block_if();
    b.get(W).i32c(8).op(0x6b).load(0).set(R);
    b.get(W)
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
        .load(0)
        .set(R);
    b.kind_is(kind("register-code")).op(0x45);
    b.block_if();
    let out = b.out;
    b.br(out);
    b.end();
    b.end();
    b.top = b.block(0x03);
    let bad = b.block(0x02);
    let m = entries.len();
    let blocks: Vec<u32> = (0..m).map(|_| b.block(0x02)).collect();
    let label = |e: Entry| -> u32 { blocks[m - 1 - entries.iter().position(|&x| x == e).expect("an entry")] };
    // The dispatch, on k.
    let size = 3 * (l + 1);
    let mut table = vec![bad; size];
    for &e in &entries {
        let keys: Vec<usize> = match e {
            Entry::Enter => vec![WORD_CELL0],
            Entry::Restart(j) => vec![restart_key(j)],
            Entry::Jump(j) => vec![jump_key(j)],
            Entry::Resume(j) => {
                let mut ks = vec![WORD_CELL0 + next(j)];
                match ins[j].name {
                    "invoke" | "lambda" => ks.push(WORD_CELL0 + next(j) - 1),
                    _ => {}
                }
                ks
            }
        };
        for k in keys {
            table[k - WORD_CELL0] = label(e);
        }
    }
    b.get(K).i32c(WORD_CELL0 as i64).op(0x6b);
    b.op(0x0e);
    uleb(&mut b.code, size as u64);
    for &t in &table {
        let rel = b.rel(t);
        uleb(&mut b.code, rel);
    }
    let rel = b.rel(bad);
    uleb(&mut b.code, rel);

    let (f, t) = (Value::FALSE.raw() as i64, Value::TRUE.raw() as i64);
    for (e_at, &e) in entries.iter().enumerate() {
        b.end();
        // What comes after this entry's code, if it falls through.
        let following = entries.get(e_at + 1).copied();
        let fall_to = |b: &mut Body, j: usize| {
            if j + 1 < ins.len() && following != Some(Entry::Jump(j + 1)) {
                let l = label(Entry::Jump(j + 1));
                b.br(l);
            }
        };
        match e {
            Entry::Enter => {
                // Room for the code's head, else more made, and in again.
                b.get(FPA).i32c(8 * HEAD).op(0x6a).get(LIM).op(0x4b);
                b.block_if();
                b.get(ST).i64c(JIT_GROW as i64).store(F_WHY);
                let out = b.out;
                b.br(out);
                b.end();
                b.get(W).i32c(8 * WORD_TWIN as i64).op(0x6b).load(0).op(0xa7).i32c(TAG_BLOBLET as i64).op(0x6b).set(W);
                let n = fixnum(cells[1]).expect("args' count") as usize;
                for k in 1..=n {
                    b.get(FPA).load(8 * (k as u64 - 1)).set(reg(k));
                }
                b.get(FPA).set(SP);
                // On to `args`, its poll.
                if following != Some(Entry::Jump(0)) {
                    let l = label(Entry::Jump(0));
                    b.br(l);
                }
                continue;
            }
            Entry::Restart(j) => {
                unspill(&mut b, live[ins[j].at]);
                continue;
            }
            Entry::Resume(j) => {
                let x = &ins[j];
                // What the call-out pushed, its value, if it gives one.
                let after = live[next(j)];
                let mut kept = spilled(x.name, after);
                if !matches!(x.name, "setglbl" | "setfield") {
                    pop_result(&mut b);
                    kept &= !1;
                }
                unspill(&mut b, kept);
                fall_to(&mut b, j);
                continue;
            }
            Entry::Jump(_) => {}
        }
        let Entry::Jump(j) = e else { unreachable!() };
        let x = &ins[j];
        let i = x.at;
        let o = |k: usize| cells[i + 1 + k];
        let ok = |k: usize| fixnum(o(k)).expect("a fixnum operand") as usize;
        // The cell of operand `k`, in the word, as an i64.
        let field = |b: &mut Body, k: usize| {
            b.get(W).i32c(8 * (WORD_CELL0 + i + 1 + k) as i64).op(0x6b).load(0);
        };
        // Operand `k` as a value: a reference read from the word.
        let value = |b: &mut Body, k: usize| {
            if o(k) == REF {
                field(b, k);
            } else {
                b.i64c(o(k) as i64);
            }
        };
        let resume = WORD_CELL0 + next(j);
        match x.name {
            "args" => {
                let a = next(j);
                poll(&mut b, live[a], restart_key(1));
            }
            "const" => {
                value(&mut b, 0);
                b.set(RES);
            }
            "global" => {
                field(&mut b, 0);
                b.op(0xa7).i32c(TAG_BLOBLET as i64 + 8 * GLOBAL_VALUE as i64).op(0x6b).load(0).set(RES);
            }
            "setglbl" => {
                // One more write, for the guards (`global-guard`); then the
                // value stored, through the barrier.
                field(&mut b, 0);
                b.set(B);
                b.get(B).op(0xa7).i32c(TAG_BLOBLET as i64).op(0x6b).set(U);
                b.get(U).i32c(8 * GLOBAL_WRITES as i64).op(0x6b).tee(T);
                b.get(T).load(0).i64c(Value::fixnum(1).raw() as i64).op(0x7c).store(0);
                b.get(U).i32c(8 * GLOBAL_VALUE as i64).op(0x6b).set(T);
                b.get(RES).set(A);
                b.barrier(A, T);
                b.block_if();
                b.get(B).set(R);
                callout_store(&mut b, live[next(j)], GLOBAL_VALUE, resume);
                b.end();
                b.get(T).get(A).store(0);
            }
            "reg" => {
                b.get(reg(ok(0))).set(RES);
            }
            "setreg" => {
                b.get(RES).set(reg(ok(0)));
            }
            "movereg" => {
                b.get(reg(ok(0))).set(reg(ok(1)));
            }
            "lexical" => {
                b.get(CLO)
                    .op(0xa7)
                    .i32c(TAG_BLOBLET as i64 + 8 * (CLOSURE_FREE0 + ok(0)) as i64)
                    .op(0x6b)
                    .load(0)
                    .set(RES);
            }
            "save" => {
                let n = ok(0);
                // Past the machine's limit, its trap.
                b.get(SP).get(BASE).op(0x6b).i32c(3).op(0x76).i32c(n as i64).op(0x6a).i32c(DS_LIMIT as i64).op(0x4b);
                b.block_if();
                b.get(ST).i64c(CALLOUT_OVERFLOW as i64).store(F_AUX);
                b.get(ST).i64c(JIT_CALLOUT as i64).store(F_WHY);
                b.i32c(resume as i64).set(K);
                let out = b.out;
                b.br(out);
                b.end();
                // Short of room: more made, and this again.
                b.get(SP).i32c(8 * (n as i64 + HEAD)).op(0x6a).get(LIM).op(0x4b);
                b.block_if();
                spill(&mut b, live[i]);
                b.get(ST).i64c(JIT_GROW as i64).store(F_WHY);
                b.i32c(restart_key(j) as i64).set(K);
                let out = b.out;
                b.br(out);
                b.end();
                if n <= 16 {
                    for s in 0..n {
                        b.get(SP).i64c(f).store(8 * s as u64);
                    }
                    b.sp_by(n as i64);
                } else {
                    b.get(SP).i32c(8 * n as i64).op(0x6a).set(T);
                    let done = b.block(0x02);
                    let again = b.block(0x03);
                    b.get(SP).get(T).op(0x4f);
                    b.op(0x0d);
                    let r = b.rel(done);
                    uleb(&mut b.code, r);
                    b.get(SP).i64c(f).store(0);
                    b.sp_by(1);
                    b.br(again);
                    b.end();
                    b.end();
                }
            }
            "pop" => {
                b.sp_by(-(ok(0) as i64));
            }
            "stack" | "setstk" | "load" | "store" => {
                let (r, n) = match x.name {
                    "stack" | "setstk" => (RES, ok(0)),
                    _ => (reg(ok(0)), ok(1)),
                };
                if matches!(x.name, "stack" | "load") {
                    b.get(FPA).load(8 * n as u64).set(r);
                } else {
                    b.get(FPA).get(r).store(8 * n as u64);
                }
            }
            "field" => {
                b.get(RES).op(0xa7).i32c(TAG_BLOBLET as i64 + 8 * ok(0) as i64).op(0x6b).load(0).set(RES);
            }
            "setfield" => {
                b.get(RES).op(0xa7).i32c(TAG_BLOBLET as i64 + 8 * ok(0) as i64).op(0x6b).set(T);
                b.get(reg(ok(1))).set(A);
                b.barrier(A, T);
                b.block_if();
                b.get(RES).set(R);
                b.get(reg(ok(1))).set(A);
                callout_store(&mut b, live[next(j)], ok(0), resume);
                b.end();
                b.get(T).get(A).store(0);
            }
            "op1" => {
                let r = ok(0);
                let car = r == routine("pair-car") as usize;
                let done = b.block(0x02);
                b.get(RES).i64c(7).op(0x83).i64c(TAG_PAIR as i64).op(0x51);
                b.block_if();
                b.get(RES).op(0xa7).i32c(TAG_PAIR as i64).op(0x6b).load(if car { 0 } else { 8 }).set(RES);
                b.br(done);
                b.end();
                // Not a pair: the routine's, which traps.
                spill(&mut b, spilled(x.name, live[next(j)]));
                push(&mut b, &[RES]);
                callout(&mut b, CALLOUT_ROUTINE | (r as u64) << 8, resume);
                b.end();
            }
            "op2" | "op2imm" => {
                let r = ROUTINES[ok(0)].0;
                if x.name == "op2" {
                    b.get(reg(ok(1)));
                } else {
                    value(&mut b, 1);
                }
                b.set(B);
                b.get(RES).set(A);
                if r == "eq" {
                    b.i64c(t).i64c(f).get(A).get(B).op(0x51).op(0x1b).set(RES);
                } else {
                    // Fixnums here; anything else, a bignum or a sum past a
                    // fixnum, the routine's.
                    let done = b.block(0x02);
                    let slow = b.block(0x02);
                    b.get(A).get(B).op(0x84).i64c(7).op(0x83).op(0x50).op(0x45);
                    b.op(0x0d);
                    let rel = b.rel(slow);
                    uleb(&mut b.code, rel);
                    match r {
                        "int-add" | "int-sub" => {
                            let add = r == "int-add";
                            b.get(A).get(B).op(if add { 0x7c } else { 0x7d }).set(R);
                            if add {
                                b.get(A).get(R).op(0x85).get(B).get(R).op(0x85).op(0x83);
                            } else {
                                b.get(A).get(B).op(0x85).get(A).get(R).op(0x85).op(0x83);
                            }
                            b.i64c(0).op(0x53);
                            b.op(0x0d);
                            let rel = b.rel(slow);
                            uleb(&mut b.code, rel);
                            b.get(R).set(RES);
                        }
                        _ => {
                            b.i64c(t).i64c(f).get(A).get(B).op(if r == "int-eq" { 0x51 } else { 0x53 }).op(0x1b).set(RES);
                        }
                    }
                    b.br(done);
                    b.end();
                    spill(&mut b, spilled(x.name, live[next(j)]));
                    push(&mut b, &[A, B]);
                    callout(&mut b, CALLOUT_ROUTINE | (ok(0) as u64) << 8, resume);
                    b.end();
                }
            }
            "prim1" | "prim2" | "prim2imm" | "prim3imm" | "prim4imm" => {
                // A primitive that never collects: in line if it is one of
                // `INLINE_PRIMS`, on its operands pushed; else, or where
                // that leaves it, the machine's, with no safepoint, what is
                // live kept under its operands.
                let p = ok(0) as u64;
                let operands = |b: &mut Body| -> Vec<u32> {
                    b.get(RES).set(A);
                    let mut ops = vec![A];
                    match x.name {
                        "prim2" => ops.push(reg(ok(1))),
                        "prim2imm" | "prim3imm" | "prim4imm" => {
                            value(b, 1);
                            b.set(B);
                            ops.push(B);
                            if x.name != "prim2imm" {
                                ops.push(reg(ok(2)));
                            }
                            if x.name == "prim4imm" {
                                ops.push(reg(ok(3)));
                            }
                        }
                        _ => {}
                    }
                    ops
                };
                // `RESULT`, and an operand for each after `p`.
                let count = x.n;
                let done = b.block(0x02);
                if let Some(name) = compiled_prim(p as i64, count as i64) {
                    let slow = b.block(0x02);
                    let ops = operands(&mut b);
                    push(&mut b, &ops);
                    b.fail = Some(slow);
                    b.inline_prim(name, count as i64, 0);
                    b.fail = None;
                    pop_result(&mut b);
                    b.br(done);
                    b.end();
                    b.sp_by(-(count as i64));
                }
                spill(&mut b, spilled(x.name, live[next(j)]));
                let ops = operands(&mut b);
                push(&mut b, &ops);
                callout(&mut b, CALLOUT_PURE | p << 8 | (ops.len() as u64) << 40, resume);
                b.end();
            }
            "prim" | "lambda" | "cellular" => {
                // What may collect: the machine's, as its cell would run,
                // with nothing live in the registers; but first, on the
                // operands pushed, in line, what the cellular code runs so.
                let n = ok(1);
                let regs: Vec<u32> = (1..=n).map(reg).collect();
                push(&mut b, &regs);
                let (r, k) = match x.name {
                    "prim" => (routine("prim"), WORD_CELL0 + i + 1),
                    "lambda" => (ok(2) as u64, WORD_CELL0 + i + 1),
                    _ => (ok(0) as u64, resume),
                };
                let done = b.block(0x02);
                let inline = match x.name {
                    "prim" => compiled_prim(ok(0) as i64, n as i64).is_some(),
                    "lambda" => r == routine("closure") && n as i64 <= MAX_FREE,
                    _ => r == routine("cons") || r == routine("field@"),
                };
                if inline {
                    let slow = b.block(0x02);
                    b.fail = Some(slow);
                    match x.name {
                        "prim" => {
                            let name = compiled_prim(ok(0) as i64, n as i64).expect("compiled");
                            b.safepoint(0);
                            b.inline_prim(name, n as i64, 0);
                        }
                        "lambda" => b.closure_top(WORD_CELL0 + i, n as i64),
                        _ if r == routine("cons") => b.cons_top(0),
                        _ => b.field_at_top(0),
                    }
                    b.fail = None;
                    pop_result(&mut b);
                    b.br(done);
                    b.end();
                }
                callout(&mut b, CALLOUT_ROUTINE | r << 8, k);
                b.end();
            }
            "invoke" | "tailinvoke" | "invokeself" => {
                let tail = x.name == "tailinvoke";
                let me = x.name == "invokeself";
                let n = ok(0);
                let done = b.block(0x02);
                let slow = b.block(0x02);
                b.fail = Some(slow);
                b.get(FUEL).op(0x50).exit_if(0);
                if !me {
                    callee(&mut b);
                }
                b.limits(-(n as i64), !tail, 0);
                b.spend();
                if me {
                    b.push_return(resume);
                    b.get(SP).set(FPA);
                    b.i32c(jump_key(0) as i64).set(K);
                    let top = b.top;
                    b.br(top);
                } else {
                    let base = if tail { FPA } else { SP };
                    for k in 1..=n {
                        b.get(base).get(reg(k)).store(8 * (k as u64 - 1));
                    }
                    if tail {
                        b.get(FPA).i32c(8 * n as i64).op(0x6a).set(SP);
                    } else {
                        b.sp_by(n as i64);
                        b.push_return(resume);
                        b.get(SP).i32c(8 * n as i64).op(0x6b).set(FPA);
                    }
                    b.get(RES).set(CLO);
                    b.go(B);
                }
                b.fail = None;
                b.end();
                // The machine's call: anything but a cellular closure, or
                // past a limit, or out of fuel.
                let mut regs: Vec<u32> = (1..=n).map(reg).collect();
                regs.push(if me { CLO } else { RES });
                push(&mut b, &regs);
                let r = if tail { routine("tailcall") } else { routine("call") };
                callout(&mut b, CALLOUT_ROUTINE | r << 8, WORD_CELL0 + i + 1);
                b.end();
                let _ = done;
            }
            "return" => {
                let slow = b.block(0x02);
                b.fail = Some(slow);
                b.get(FUEL).op(0x50).exit_if(0);
                // A return to below the run's base, or through a prompt or
                // a mark, is the machine's.
                b.get(ST).load(F_RS_LEN).get(ST).load(F_RS_BASE).op(0x58).exit_if(0);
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
                b.get(B).i64c(MARK_MARK.raw() as i64).op(0x51).op(0x72).exit_if(0);
                b.fail = None;
                b.get(FPA).get(RES).store(0);
                b.get(FPA).i32c(8).op(0x6a).set(SP);
                b.get(U).load(8).op(0xa7).i32c(3).op(0x76).set(K);
                b.get(BASE).get(U).load(16).op(0xa7).op(0x6a).set(FPA);
                b.get(U).load(24).set(CLO);
                b.get(ST).get(ST).load(F_RS_LEN).i64c(4).op(0x7d).store(F_RS_LEN);
                b.spend();
                // Back into this same code (a recursion's return): its
                // resume, without leaving. Only where the code calls
                // itself: the branch back costs code that loops.
                if recursive {
                    b.get(B).op(0xa7).i32c(TAG_BLOBLET as i64).op(0x6b).get(W).op(0x46);
                    b.block_if();
                    let top = b.top;
                    b.br(top);
                    b.end();
                }
                b.get(B).op(0xa7).i32c(TAG_BLOBLET as i64).op(0x6b).set(W);
                b.i32c(1).set(X);
                let out = b.out;
                b.br(out);
                b.end();
                push(&mut b, &[RES]);
                callout(&mut b, CALLOUT_ROUTINE | routine("return") << 8, WORD_CELL0 + i + 1);
            }
            "branch" | "branchf" | "brancht" | "global-guard" => {
                let to = target(cells, x).expect("a branch's target");
                match x.name {
                    "branch" => {}
                    "global-guard" => {
                        field(&mut b, 0);
                        b.op(0xa7).i32c(TAG_BLOBLET as i64 + 8 * GLOBAL_WRITES as i64).op(0x6b).load(0);
                        b.i64c(o(1) as i64).op(0x52);
                        b.block_if();
                    }
                    _ => {
                        b.get(RES).i64c(f).op(if x.name == "branchf" { 0x51 } else { 0x52 });
                        b.block_if();
                    }
                }
                let tj = at_of(to);
                if to > i {
                    let l = label(Entry::Jump(tj));
                    b.br(l);
                } else {
                    poll(&mut b, live[to], restart_key(tj));
                    b.i32c(jump_key(tj) as i64).set(K);
                    let top = b.top;
                    b.br(top);
                }
                if x.name != "branch" {
                    b.end();
                }
            }
            _ => unreachable!("{} is checked", x.name),
        }
        if !matches!(x.name, "return" | "tailinvoke" | "branch" | "invoke" | "invokeself") {
            fall_to(&mut b, j);
        }
    }
    b.end(); // bad
    b.op(0x00);
    b.end(); // the loop
    b.end(); // the exit
    b.epilogue();
    b.op(0x0b);
    assert_eq!(b.depth, 0);
    Some(b.code)
}

/// The module of register word `cells`, as [`super::compile`]'s.
pub fn compile(cells: &[u64]) -> Option<Vec<u8>> {
    Some(module(&function(cells)?, &LOCALS))
}

/// What a call-out at an instruction keeps of what is live after it: all
/// but what it gives, `RESULT`, unless it gives nothing.
fn spilled(name: &str, after: u16) -> u16 {
    match name {
        "setglbl" | "setfield" => after,
        // What may collect keeps nothing in registers (`liveness`).
        "prim" | "lambda" | "cellular" | "invoke" | "invokeself" => 0,
        _ => after & !1,
    }
}

/// The registers of mask `live` pushed: `RESULT`, then `REG1`… up.
fn spill(b: &mut Body, live: u16) {
    let regs: Vec<u32> = (0..=REGS).filter(|&k| live & (1 << k) != 0).map(|k| if k == 0 { RES } else { reg(k) }).collect();
    push(b, &regs);
}

/// The value on top popped into `RESULT`.
fn pop_result(b: &mut Body) {
    b.sp_by(-1);
    b.get(SP).load(0).set(RES);
}

/// Those pushed by [`spill`] popped.
fn unspill(b: &mut Body, live: u16) {
    let regs: Vec<u32> = (0..=REGS).filter(|&k| live & (1 << k) != 0).map(|k| if k == 0 { RES } else { reg(k) }).collect();
    let n = regs.len() as i64;
    if n == 0 {
        return;
    }
    b.sp_by(-n);
    for (s, &r) in regs.iter().enumerate() {
        b.get(SP).load(8 * s as u64).set(r);
    }
}

/// The i64 locals `ls` pushed, the first deepest.
fn push(b: &mut Body, ls: &[u32]) {
    for (s, &l) in ls.iter().enumerate() {
        b.get(SP).get(l).store(8 * s as u64);
    }
    if !ls.is_empty() {
        b.sp_by(ls.len() as i64);
    }
}

/// Out to the machine for call-out `aux`, and on at `key` after.
fn callout(b: &mut Body, aux: u64, key: usize) {
    b.get(ST).i64c(aux as i64).store(F_AUX);
    b.get(ST).i64c(JIT_CALLOUT as i64).store(F_WHY);
    b.i32c(key as i64).set(K);
    let out = b.out;
    b.br(out);
}

/// A store of `A` into field `k` of the bloblet in `R` by the machine, the
/// registers of `live` kept.
fn callout_store(b: &mut Body, live: u16, k: usize, key: usize) {
    spill(b, live);
    b.i64c(Value::fixnum(k as i64).raw() as i64).set(B);
    push(b, &[R, B, A]);
    callout(b, CALLOUT_STORE, key);
}

/// A poll: out of fuel, the registers of `live` pushed and out, to begin
/// again at `key`; else a unit spent.
fn poll(b: &mut Body, live: u16, key: usize) {
    b.get(FUEL).op(0x50);
    b.block_if();
    spill(b, live);
    b.get(ST).i64c(JIT_POLL as i64).store(F_WHY);
    b.i32c(key as i64).set(K);
    let out = b.out;
    b.br(out);
    b.end();
    b.spend();
}

/// `RESULT` checked a cellular closure, as the cellular call checks one
/// (else to `Body::fail`); its word into `B`.
fn callee(b: &mut Body) {
    b.get(RES).i64c(7).op(0x83).i64c(TAG_BLOBLET as i64).op(0x52).exit_if(0);
    b.get(RES).op(0xa7).i32c(TAG_BLOBLET as i64).op(0x6b).set(T);
    b.get(T).i32c(8).op(0x6b).load(0).tee(R).i64c(7).op(0x83).i64c(TAG_TRAILER as i64).op(0x52).exit_if(0);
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
        .exit_if(0);
    b.get(T).i32c(8 * CLOSURE_WORD as i64).op(0x6b).load(0).set(B);
}

#[cfg(test)]
mod tests {
    use super::*;
    use fixpt_heap::layout::regcode::{conv, op};

    /// An operand: a fixnum, a reference, or where a branch goes (an
    /// instruction's index).
    #[derive(Clone, Copy)]
    enum O {
        X(i64),
        Ref,
        To(usize),
    }

    /// The cells of instructions `code`, branches resolved.
    fn assemble(code: &[(&str, Vec<O>)]) -> Vec<u64> {
        let mut at = Vec::new();
        let mut n = 0;
        for (_, os) in code {
            at.push(n);
            n += 1 + os.len();
        }
        let mut cells = Vec::new();
        for (j, (name, os)) in code.iter().enumerate() {
            cells.push(Value::fixnum(op(name) as i64).raw());
            for o in os {
                cells.push(match *o {
                    O::X(v) => Value::fixnum(v).raw(),
                    O::Ref => REF,
                    O::To(t) => Value::fixnum(at[t] as i64 - (at[j] + 1 + os.len()) as i64).raw(),
                });
            }
        }
        cells
    }

    fn prim(name: &str) -> i64 {
        fixpt_runtime::PRIMITIVES.iter().position(|d| d.name == name).expect("a primitive") as i64
    }

    fn r(name: &str) -> O {
        O::X(routine(name) as i64)
    }

    /// A word of every instruction compiled.
    fn every() -> Vec<u64> {
        use O::*;
        let pure = prim("%fx26-mul");
        assemble(&[
            ("args", vec![X(2)]),
            ("save", vec![X(3)]),
            ("store", vec![X(1), X(0)]),
            ("store", vec![X(2), X(1)]),
            // 4: a loop's head.
            ("load", vec![X(1), X(0)]),
            ("const", vec![Ref]),
            ("const", vec![X(7)]),
            ("global", vec![Ref]),
            ("setglbl", vec![Ref]),
            ("reg", vec![X(1)]),
            ("setreg", vec![X(3)]),
            ("movereg", vec![X(3), X(4)]),
            ("lexical", vec![X(0)]),
            ("stack", vec![X(0)]),
            ("setstk", vec![X(2)]),
            ("op1", vec![r("pair-car")]),
            ("op1", vec![r("pair-cdr")]),
            ("op2", vec![r("int-add"), X(4)]),
            ("op2", vec![r("int-sub"), X(4)]),
            ("op2imm", vec![r("int-less"), X(3)]),
            ("op2imm", vec![r("int-eq"), Ref]),
            ("op2", vec![r("eq"), X(1)]),
            ("field", vec![X(2)]),
            ("setfield", vec![X(2), X(1)]),
            ("prim1", vec![X(pure)]),
            ("prim2", vec![X(pure), X(1)]),
            ("prim2imm", vec![X(pure), X(3)]),
            ("prim3imm", vec![X(pure), X(3), X(2)]),
            ("prim4imm", vec![X(pure), X(3), X(2), X(1)]),
            ("prim", vec![X(prim("string-ref")), X(2)]),
            ("lambda", vec![Ref, X(2), r("closure")]),
            ("cellular", vec![r("cons"), X(2)]),
            ("cellular", vec![r("field@"), X(2)]),
            ("prim1", vec![X(prim("%bloblet-fields"))]),
            ("prim", vec![X(prim("%region-cons")), X(3)]),
            ("load", vec![X(1), X(0)]),
            ("invoke", vec![X(1), X(conv("fx") as i64)]),
            ("invokeself", vec![X(2)]),
            ("global-guard", vec![Ref, X(0), To(41)]),
            ("branchf", vec![To(4)]),
            ("brancht", vec![To(43)]),
            // 41
            ("branch", vec![To(4)]),
            ("pop", vec![X(3)]),
            // 43
            ("pop", vec![X(3)]),
            ("tailinvoke", vec![X(1), X(conv("cellular") as i64)]),
        ])
    }

    #[test]
    fn every_instruction_compiles() {
        let cells = every();
        assert!(eligible(&cells));
        let m = compile(&cells).expect("a module");
        assert_eq!(&m[..8], b"\0asm\x01\0\0\0");
        // For a host to validate: `FIXPT_WASM_DUMP_REG=FILE`.
        if let Ok(path) = std::env::var("FIXPT_WASM_DUMP_REG") {
            std::fs::write(path, &m).expect("the module written");
        }
    }

    #[test]
    fn a_frame_of_different_sizes_where_paths_meet_is_declined() {
        use O::*;
        // A branch past a `save` to where it is not.
        let cells = assemble(&[
            ("args", vec![X(0)]),
            ("branchf", vec![To(3)]),
            ("save", vec![X(1)]),
            ("const", vec![X(1)]),
            ("return", vec![]),
        ]);
        assert!(!eligible(&cells));
        // Too many arguments, and `vargs`.
        assert!(!eligible(&assemble(&[("args", vec![X(9)]), ("return", vec![])])));
        assert!(!eligible(&assemble(&[("vargs", vec![]), ("return", vec![])])));
        assert!(eligible(&assemble(&[("args", vec![X(8)]), ("return", vec![])])));
    }

    #[test]
    fn what_is_live_where_a_loop_begins() {
        use O::*;
        // REG1 counted down; REG2 read after the loop.
        let cells = assemble(&[
            ("args", vec![X(2)]),
            ("reg", vec![X(1)]),
            ("op2imm", vec![r("int-sub"), X(1)]),
            ("setreg", vec![X(1)]),
            ("brancht", vec![To(1)]),
            ("reg", vec![X(2)]),
            ("return", vec![]),
        ]);
        let ins = decode(&cells).expect("decoded");
        let live = liveness(&cells, &ins);
        assert_eq!(live[ins[1].at], 0b110);
        assert_eq!(live[ins[5].at], 0b100);
    }
}
