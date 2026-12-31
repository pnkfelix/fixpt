//! `fixpt-runtime` — the numeric tower, equality, printing, primitives, and the
//! session state they share.
//!
//! Everything here is engine-independent: the AST interpreter and the bytecode
//! VM use the same primitives, the same `equal?`, the same printer, so a
//! difference between them cannot come from this layer.

pub mod cmarks;

/// fixpt's native convention on the machine this is, declared (`TODO.md`
/// §97, `docs/research/declared-conventions.md`): its clauses, one to a
/// line, canonical, as `fixpt_native::direct::native_convention_of` makes
/// them (a test there says so). Both checkers compare a program's
/// `define-convention` with it, and `native-convention` gives it to a
/// program: x86_64's on x86_64, arm64's everywhere else.
#[cfg(target_arch = "x86_64")]
pub const NATIVE_CONVENTION: &str = NATIVE_CONVENTION_X86_64;
#[cfg(not(target_arch = "x86_64"))]
pub const NATIVE_CONVENTION: &str = NATIVE_CONVENTION_ARM64;
/// Each machine's, whichever this is.
pub const NATIVE_CONVENTION_ARM64: &str = include_str!("native-arm64.conv");
pub const NATIVE_CONVENTION_X86_64: &str = include_str!("native-x86_64.conv");
/// The same, but for its barrier (`TODO.md` §347): a routine called
/// before a store of a value, the slot's address and the value given,
/// which marks what fixpt's heap needs, unless a test the declaration
/// states, in line, says nothing is needed; and the state's fields those
/// read. As `fixpt_native::direct::native_convention_before_of` makes it.
pub const NATIVE_CONVENTION_BEFORE_ARM64: &str = include_str!("native-arm64-before.conv");
pub const NATIVE_CONVENTION_BEFORE_X86_64: &str = include_str!("native-x86_64-before.conv");
/// The same as `NATIVE_CONVENTION_X86_64`, but its heap pointer in
/// registers (`TODO.md` §350, `docs/research/convention-states.md`): the
/// heap's next free word and its limit in `r12` and `r13`, kept so by
/// every call and routine, its routines fixpt's but giving the heap back to
/// its home and taking it again (`held-…`). As
/// `fixpt_native::direct::native_convention_held_of` makes it. arm64 has
/// none.
pub const NATIVE_CONVENTION_HELD_X86_64: &str = include_str!("native-x86_64-held.conv");
/// Every native convention this machine supports: `NATIVE_CONVENTION`
/// first. Both checkers accept a declaration that is one of them, and
/// `native-conventions` gives them to a program. A procedure of one whose
/// `heap` clause is not the first's is of another state (§350), which a
/// type names by the declaration's name, converted where it meets the
/// first's (§352).
#[cfg(target_arch = "x86_64")]
pub const NATIVE_CONVENTIONS: &[&str] = &[NATIVE_CONVENTION_X86_64, NATIVE_CONVENTION_BEFORE_X86_64, NATIVE_CONVENTION_HELD_X86_64];
#[cfg(not(target_arch = "x86_64"))]
pub const NATIVE_CONVENTIONS: &[&str] = &[NATIVE_CONVENTION_ARM64, NATIVE_CONVENTION_BEFORE_ARM64];
/// Clauses of the native convention as it was, which both checkers accept
/// still in place of the current one of the same role, since code written
/// to them still runs: the `closures` clause before every procedure's code
/// ran (`docs/research/code-stubs.md`; `fixpt_native`'s
/// `closures_before_stubs`, which a test says it is). The checker written
/// in FX-26 has them too (`k-conv-older`).
pub const NATIVE_CONVENTION_OLDER: &[&str] = &["(closures (kind 41) (code-field 2) (first-free-field 3) (native-when-code-at-least code-lo))"];

pub mod crossing;
pub mod data;
pub mod disasm;
pub mod eqtable;
pub mod equal;
pub mod literal;
pub mod mapfile;
pub mod mapstore;
pub mod error;
pub mod evidence;
pub mod host;
pub mod num;
pub mod port;
pub mod prim;
pub mod print;
pub mod show;
pub mod runtime;
pub mod sched;
pub mod sockets;
pub mod syscall;
#[cfg_attr(not(unix), path = "wasm/tty.rs")]
pub mod tty;
pub mod world;

pub use error::{Outcome, Thrown};
pub use num::N;
pub use prim::{integer_value, low_64_bits, never_collects, EngineOp, PrimDef, PrimKind, PRIMITIVES};
pub use print::{display_value, write_value, write_value_fx26};
pub use runtime::{CallNative, MachineCode, NativeExit, PlaceCode, RunWord, Runtime, Sink, Sessions, Stage, StageLower, StageWrap};

use fixpt_heap::Value;

/// Convert a reader literal into a heap number.
pub fn num_from_literal(rt: &mut Runtime, n: &fixpt_read::Num) -> Value {
    num_in_heap(&mut rt.heap, n)
}

/// Number literal `n` in `heap`, as [`num_from_literal`] makes it.
pub fn num_in_heap(heap: &mut fixpt_heap::Heap, n: &fixpt_read::Num) -> Value {
    lift(n).store(heap)
}

fn lift(n: &fixpt_read::Num) -> N {
    use fixpt_read::Num as L;
    match n {
        L::Int(i) => N::Fix(*i),
        L::Real(x) => N::Flo(*x),
        L::Big { negative, digits, radix } => {
            let b = num_bigint::BigInt::parse_bytes(digits.as_bytes(), *radix)
                .unwrap_or_else(|| num_bigint::BigInt::from(0));
            N::big(if *negative { -b } else { b })
        }
        L::Ratio(a, b) => {
            let (na, nb) = (lift(a), lift(b));
            match na.div(&nb) {
                Ok(v) => v,
                // `n/0` in source: leave it as the numerator rather than
                // failing in the reader, and let arithmetic report it.
                Err(_) => na,
            }
        }
    }
}
