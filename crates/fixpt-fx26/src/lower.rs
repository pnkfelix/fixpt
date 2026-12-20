//! Lowering to Scheme that keeps what the checker proved.
//!
//! Not erasure. FX-87's eraser threw the checker's knowledge away, and adding
//! it back as `%fx-note` claims was an afterthought (`docs/repository.md`, "What a front end
//! proves, the compiler uses"). Here the claims are the point: the output is
//! ordinary Scheme, runnable by any Scheme, and wherever the checker proved
//! something the compiler can use, the expression carries it as an inert
//! quoted note —
//!
//! ```scheme
//! (begin '(%fx-note (integrable car) (pure) (basis checked) (because "pure"))
//!        (car fx:p))
//! ```
//!
//! — which the expander reads into the Core IR's facts table. Three claims:
//!
//! * `(integrable P)` — the operator is the standard binding for the Scheme
//!   primitive `P`. The initial environment cannot be assigned (a later
//!   `define` of the same name *shadows* it, and is lowered to another
//!   global), so the call may skip the global.
//! * `(pure)` — the application's effect, after masking, is `pure`, so its
//!   value may be dropped when unused.
//! * `(no-escape)` — the expression allocates, masking removed every
//!   allocation, and its value is first-order data, which could hold no
//!   closure keeping an allocation its type does not name: nothing it
//!   allocates outlives it.
//!
//! Descriptions go: `plambda` lowers to its body, `proj` to its operand, `the`
//! to its expression, and parameter types are dropped. A program's own names
//! are prefixed `fx:`, so they can neither capture nor clobber a Scheme name,
//! and a top-level name defined twice becomes two globals, since the second
//! `define` shadows the first rather than assigning it.

use crate::ast::{ArmBind, BlobletOp, Exp, ExpId};
use crate::check::{Checker, Datum};
use crate::sx::Sx;
use fixpt_read::Sym;
use fixpt_hash::HashMap;

/// Whether standard operation `name` cannot fail, whatever its arguments
/// of their types (`DONE.md` §85): arithmetic on `int` (a bignum, so no
/// overflow), comparisons, the shape predicates, `cons`; the fixed widths'
/// operations and the floats', but for a division or remainder (by zero)
/// and a conversion to `int` (of a float not integral). Not `car`, `cdr`,
/// an index, `quotient`, `length` (of a cyclic list), `error`.
pub(crate) fn total_operation(name: &str) -> bool {
    const TOTAL: &[&str] = &[
        "+", "-", "*", "<", ">", "=", "<=", ">=", "not", "eq?", "bool=?", "cons", "max", "min", "zero?", "null?",
        "pair?", "int?", "f64?", "f32?", "char?", "bool?", "string?", "symbol?", "procedure?", "array?", "ref?",
        "sum?", "product?", "vector?", "bytevector?", "keyword?", "utf8?", "utf8-length", "utf8-byte-length", "utf8=?", "utf8->string",
        "bytes-length", "bytes=?", "bytes->bytevector", "str-length", "str=?", "str<?", "str->string", "bytes-fingerprint", "utf8-fingerprint", "string-fingerprint", "bitwise-and", "bitwise-ior", "bitwise-xor", "bitwise-not",
        "string-append", "string-length", "string=?", "string<?", "string<=?", "string>?", "string>=?", "char=?",
        "char<?", "char<=?", "char>?", "char>=?", "char->integer", "char-upcase", "char-downcase", "symbol->string",
        "string->symbol", "gensym", "gensym?", "symbol=?", "symbol->keyword", "keyword->symbol", "int->f64", "int->f32", "f64->string", "f32->string", "f32->f64", "f64->f32",
        "string-hash", "char-in?", "wcell-nil", "wcell-unit", "wglobal=?", "equal?", "eqv-by?", "%eqv?",
    ];
    // What is lowered to the identity (`wcell-int` and its kin) does nothing.
    if TOTAL.contains(&name) || STANDARD.iter().any(|(n, l, _)| *n == name && *l == "%fx26-identity") {
        return true;
    }
    let partial = |t: &str, rest: &str| matches!(rest, "-quotient" | "-remainder") || (rest == "->int" && t.starts_with('f'));
    ["i8", "u8", "i32", "u32", "i64", "u64", "f64", "f32"].iter().any(|t| {
        name.strip_prefix(t).is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_digit()) && !partial(t, rest))
            || (name.strip_prefix("int->") == Some(t) && !t.starts_with('f'))
    })
}

/// How each standard FX-26 name is lowered, and whether it means exactly what
/// the Scheme name does — in which case, if the engine has it as a
/// primitive, an application may be claimed `integrable`.
pub const STANDARD: &[(&str, &str, bool)] = &[
    // Overflow past a fixnum traps, as on every machine (PLAN.md, Q2).
    ("+", "%fx26-add", true),
    ("-", "%fx26-sub", true),
    ("length", "length", true),
    ("=", "=", true),
    ("cons", "cons", true),
    ("rcons", "%region-cons", false),
    ("rnew", "%region-new", false),
    ("rmake-array", "%region-make-array", false),
    ("rmake-string", "%region-make-string", false),
    ("rmake-icell", "%region-make-icell", false),
    ("car", "car", true),
    ("cdr", "cdr", true),
    ("null?", "null?", true),
    // The shape predicates (`check::SHAPES`); `unit` is a symbol at run time.
    ("pair?", "pair?", true),
    ("int?", "exact-integer?", true),
    ("char?", "char?", true),
    ("bool?", "boolean?", true),
    ("string?", "string?", true),
    ("f64?", "%fx26-datum-f64?", false),
    ("vector?", "vector?", true),
    ("bytevector?", "bytevector?", true),
    ("symbol?", "symbol?", true),
    ("procedure?", "%fx26-procedure?", false),
    ("array?", "%fx26-array?", false),
    ("f32?", "%fx26-f32?", false),
    ("ref?", "%fx26-box?", false),
    ("sum?", "%fx26-sum?", false),
    ("product?", "%fx26-product?", false),
    ("keyword?", "%fx26-keyword?", false),
    ("nil", "'()", false),
    ("no-pair", "'()", false),
    ("set-car!", "%fx26-set-car!", false),
    ("stay-cellular", "%stay-cellular", false),
    ("set-cdr!", "%fx26-set-cdr!", false),
    ("new", "%fx26-new", false),
    ("get", "%fx26-get", false),
    ("set", "%fx26-set", false),
    ("cwcc", "call/cc", false),
    ("<", "<", true),
    (">", ">", true),
    ("<=", "<=", true),
    (">=", ">=", true),
    ("*", "%fx26-mul", true),
    ("modulo", "modulo", true),
    ("quotient", "%fx26-quotient", true),
    ("not", "not", true),
    ("char=?", "char=?", true),
    ("char-whitespace?", "char-whitespace?", true),
    ("char-numeric?", "char-numeric?", true),
    ("char-alphabetic?", "char-alphabetic?", true),
    ("char-downcase", "char-downcase", true),
    ("char->integer", "char->integer", true),
    ("integer->char", "integer->char", true),
    ("char-in?", "%fx26-char-in?", false),
    ("string-append", "string-append", true),
    ("string-length", "string-length", true),
    ("string-ref", "string-ref", true),
    ("substring", "substring", true),
    ("string=?", "string=?", true),
    ("f64+", "%fx26-f64+", true),
    ("f64-", "%fx26-f64-", true),
    ("f64*", "%fx26-f64*", true),
    ("f64/", "%fx26-f64/", true),
    ("f64-min", "%fx26-f64-min", true),
    ("f64-max", "%fx26-f64-max", true),
    ("f64-atan2", "%fx26-f64-atan2", true),
    ("f64-expt", "%fx26-f64-expt", true),
    ("f64<", "%fx26-f64<", true),
    ("f64<=", "%fx26-f64<=", true),
    ("f64>", "%fx26-f64>", true),
    ("f64>=", "%fx26-f64>=", true),
    ("f64=", "%fx26-f64=", true),
    ("f64-abs", "%fx26-f64-abs", true),
    ("f64-neg", "%fx26-f64-neg", true),
    ("f64-sqrt", "%fx26-f64-sqrt", true),
    ("f64-floor", "%fx26-f64-floor", true),
    ("f64-ceiling", "%fx26-f64-ceiling", true),
    ("f64-truncate", "%fx26-f64-truncate", true),
    ("f64-round", "%fx26-f64-round", true),
    ("f64-exp", "%fx26-f64-exp", true),
    ("f64-log", "%fx26-f64-log", true),
    ("f64-sin", "%fx26-f64-sin", true),
    ("f64-cos", "%fx26-f64-cos", true),
    ("f64-tan", "%fx26-f64-tan", true),
    ("f64-asin", "%fx26-f64-asin", true),
    ("f64-acos", "%fx26-f64-acos", true),
    ("f64-atan", "%fx26-f64-atan", true),
    ("f64-nan?", "%fx26-f64-nan?", true),
    ("f64-infinite?", "%fx26-f64-infinite?", true),
    ("f64-finite?", "%fx26-f64-finite?", true),
    ("int->f64", "%fx26-int->f64", true),
    ("f64->int", "%fx26-f64->int", true),
    ("f64->string", "%fx26-f64->string", true),
    ("string->f64", "%fx26-string->f64", true),
    ("f32+", "%fx26-f32+", true),
    ("f32-", "%fx26-f32-", true),
    ("f32*", "%fx26-f32*", true),
    ("f32/", "%fx26-f32/", true),
    ("f32-min", "%fx26-f32-min", true),
    ("f32-max", "%fx26-f32-max", true),
    ("f32<", "%fx26-f32<", true),
    ("f32<=", "%fx26-f32<=", true),
    ("f32>", "%fx26-f32>", true),
    ("f32>=", "%fx26-f32>=", true),
    ("f32=", "%fx26-f32=", true),
    ("f32-abs", "%fx26-f32-abs", true),
    ("f32-neg", "%fx26-f32-neg", true),
    ("f32-sqrt", "%fx26-f32-sqrt", true),
    ("f32-floor", "%fx26-f32-floor", true),
    ("f32-ceiling", "%fx26-f32-ceiling", true),
    ("f32-truncate", "%fx26-f32-truncate", true),
    ("f32-round", "%fx26-f32-round", true),
    ("f32-nan?", "%fx26-f32-nan?", true),
    ("f32-infinite?", "%fx26-f32-infinite?", true),
    ("f32-finite?", "%fx26-f32-finite?", true),
    ("int->f32", "%fx26-int->f32", true),
    ("f32->int", "%fx26-f32->int", true),
    ("f32->string", "%fx26-f32->string", true),
    ("f32->f64", "%fx26-f32->f64", true),
    ("f64->f32", "%fx26-f64->f32", true),
    ("f64->bits", "%fx26-f64->bits", true),
    ("bits->f64", "%fx26-bits->f64", true),
    ("f32->bits", "%fx26-f32->bits", true),
    ("bits->f32", "%fx26-bits->f32", true),
    ("make-flatarray", "%fx26-make-flatarray", true),
    ("flatarray-ref", "%fx26-flatarray-ref", true),
    ("flatarray-set!", "%fx26-flatarray-set!", true),
    ("flatarray-length", "%fx26-flatarray-length", true),
    ("i32-flat", "%fx26-flat-i32", true),
    ("u32-flat", "%fx26-flat-u32", true),
    ("i64-flat", "%fx26-flat-i64", true),
    ("u64-flat", "%fx26-flat-u64", true),
    ("f32-flat", "%fx26-flat-f32", true),
    ("f64-flat", "%fx26-flat-f64", true),
    ("write-out", "%fx26-write-out", true),
    ("write-err", "%fx26-write-err", true),
    ("exit", "%fx26-exit", true),
    ("read-line", "%fx26-read-line", true),
    ("read-byte", "%fx26-read-byte", true),
    ("read-bytes", "%fx26-read-bytes", true),
    ("stdin-ready?", "%fx26-stdin-ready?", true),
    ("terminal-raw", "%fx26-terminal-raw", true),
    ("terminal-restore", "%fx26-terminal-restore", true),
    ("terminal-size", "%fx26-terminal-size", true),
    ("seal-code", "%fx26-seal-code", true),
    ("native-procedure", "%fx26-native-procedure", true),
    ("native-code?", "%fx26-native-code?", true),
    ("native-convention", "%fx26-native-convention", true),
    ("native-conventions", "%fx26-native-conventions", true),
    ("clock", "%fx26-clock", true),
    ("sleep-until", "%fx26-sleep-until", true),
    ("args", "%fx26-args", true),
    ("read-file", "%fx26-read-file", true),
    ("mmap-file", "%fx26-mmap-file", true),
    ("append-file", "%fx26-append-file", true),
    ("rename-file", "%fx26-rename-file", true),
    ("delete-file", "%fx26-delete-file", true),
    ("make-directory", "%fx26-make-directory", true),
    ("listen-local", "%fx26-listen-local", true),
    ("connect-local", "%fx26-connect-local", true),
    ("accept", "%fx26-accept", true),
    ("socket-read", "%fx26-socket-read", true),
    ("socket-read-exactly", "%fx26-socket-read-exactly", true),
    ("socket-write", "%fx26-socket-write", true),
    ("socket-close", "%fx26-socket-close", true),
    ("listener-close", "%fx26-listener-close", true),
    ("sockets-reclaim!", "%fx26-sockets-reclaim!", true),
    ("bytes-fingerprint", "%fx26-bytes-fingerprint", true),
    ("utf8-fingerprint", "%fx26-utf8-fingerprint", true),
    ("string-fingerprint", "%fx26-string-fingerprint", true),
    ("%macros:expand-procedural", "%fx26-expand-procedural", true),
    ("%macros:call-procedural", "%fx26-call-procedural", true),
    ("%macros:limit", "%fx26-macro-limit", true),
    ("%macros:worlds", "%fx26-macro-worlds", true),
    ("type-at", "%fx26-type-at", true),
    ("%stage", "%fx26-stage", false),
    ("%stage-wrap", "%fx26-stage-wrap", false),
    ("%reify-effect", "%fx26-reify-effect", false),
    ("%reify-region", "%fx26-reify-region", false),
    ("%reify-type", "%fx26-reify-type", false),
    ("effect-bound", "%fx26-evidence-bound", false),
    ("type-bound", "%fx26-evidence-bound", false),
    ("%session-eval-check", "%fx26-session-eval-check", false),
    ("%session-eval-ready", "%fx26-session-eval-ready", false),
    ("%session-eval-redefines", "%fx26-session-redefines", false),
    ("%session-eval-make", "%fx26-make-session", false),
    ("%session-eval-committed!", "%fx26-session-committed!", false),
    ("make-session", "%fx26-make-session", false),
    ("stage-directory!", "%fx26-stage-directory!", false),
    ("%stage-eval-directory!", "%fx26-stage-directory!", false),
    ("session-directory!", "%fx26-session-directory!", false),
    ("%session-eval-directory!", "%fx26-session-directory!", false),
    ("%session-check", "%fx26-session-check", false),
    ("session-redefines", "%fx26-session-redefines", false),
    ("%session-ready", "%fx26-session-ready", false),
    ("%session-committed!", "%fx26-session-committed!", false),
    ("process-start", "%fx26-process-start", true),
    ("process-output", "%fx26-process-output", true),
    ("process-status", "%fx26-process-status", true),
    ("process-write", "%fx26-process-write", true),
    ("process-close-input", "%fx26-process-close-input", true),
    ("process-signal", "%fx26-process-signal", true),
    ("process-exit", "%fx26-process-exit", true),
    ("process-news", "%fx26-process-news", true),
    ("file-info", "%fx26-file-info", true),
    ("read-symlink", "%fx26-read-symlink", true),
    ("get-environment-variable", "%fx26-get-environment-variable", true),
    ("list-dir", "%fx26-list-dir", true),
    ("write-file", "%fx26-write-file", true),
    ("write-file-unflushed", "%fx26-write-file-unflushed", true),
    ("make-bytevector", "make-bytevector", true),
    ("make-pinned-bytevector", "make-pinned-bytevector", true),
    // Multi-byte integers in bytes (`TODO.md` §337, 1), R6RS's.
    ("bytevector-u16-ref", "bytevector-u16-ref", true),
    ("bytevector-s16-ref", "bytevector-s16-ref", true),
    ("bytevector-u32-ref", "bytevector-u32-ref", true),
    ("bytevector-s32-ref", "bytevector-s32-ref", true),
    ("bytevector-u64-ref", "bytevector-u64-ref", true),
    ("bytevector-s64-ref", "bytevector-s64-ref", true),
    ("bytevector-u16-set!", "bytevector-u16-set!", true),
    ("bytevector-s16-set!", "bytevector-s16-set!", true),
    ("bytevector-u32-set!", "bytevector-u32-set!", true),
    ("bytevector-s32-set!", "bytevector-s32-set!", true),
    ("bytevector-u64-set!", "bytevector-u64-set!", true),
    ("bytevector-s64-set!", "bytevector-s64-set!", true),
    ("bytes-u16-ref", "%fx26-bytes-u16-ref", true),
    ("bytes-s16-ref", "%fx26-bytes-s16-ref", true),
    ("bytes-u32-ref", "%fx26-bytes-u32-ref", true),
    ("bytes-s32-ref", "%fx26-bytes-s32-ref", true),
    ("bytes-u64-ref", "%fx26-bytes-u64-ref", true),
    ("bytes-s64-ref", "%fx26-bytes-s64-ref", true),
    ("bytevector-length", "bytevector-length", true),
    ("bytevector-u8-ref", "bytevector-u8-ref", true),
    ("bytevector-u8-set!", "%fx26-bytevector-u8-set!", true),
    ("bytevector-copy", "%fx26-bytevector-copy", true),
    ("bytevector-copy!", "%fx26-bytevector-copy!", true),
    ("bytevector=?", "%fx26-bytevector=?", true),
    ("make-string", "%fx26-make-string", true),
    ("string-set!", "%fx26-string-set!", true),
    ("string-fill!", "%fx26-string-fill!", true),
    ("string-copy", "%fx26-string-copy", true),
    ("string-copy!", "%fx26-string-copy!", true),
    ("string->utf8", "%fx26-string->utf8", true),
    ("utf8->string", "%fx26-utf8->string", true),
    // UTF-8 text (`TODO.md` §306).
    ("utf8?", "%fx26-utf8?", false),
    ("utf8-length", "%fx26-utf8-length", true),
    ("utf8-byte-length", "%fx26-utf8-byte-length", true),
    ("utf8-ref", "%fx26-utf8-ref", true),
    ("utf8-next", "%fx26-utf8-next", true),
    ("utf8-substring", "%fx26-utf8-substring", true),
    ("utf8-slice", "%fx26-utf8-slice", true),
    // Views (`TODO.md` §310).
    ("bytes-length", "%fx26-bytes-length", true),
    ("bytes-u8-ref", "%fx26-bytes-u8-ref", true),
    ("bytes-slice", "%fx26-bytes-slice", true),
    ("bytes=?", "%fx26-bytes=?", true),
    ("bytes->bytevector", "%fx26-bytes->bytevector", true),
    ("str-length", "%fx26-str-length", true),
    ("str-ref", "%fx26-str-ref", true),
    ("str-slice", "%fx26-str-slice", true),
    ("str=?", "%fx26-str=?", true),
    ("str<?", "%fx26-str<?", true),
    ("str->string", "%fx26-str->string", true),
    ("bytes-as-utf8", "%fx26-bytes-as-utf8", true),
    ("utf8=?", "%fx26-utf8=?", true),
    ("bytes->utf8", "%fx26-bytes->utf8", true),
    ("utf8->bytes", "%fx26-utf8->bytes", true),
    ("i8+", "%fx26-i8+", true),
    ("i8-", "%fx26-i8-", true),
    ("i8*", "%fx26-i8*", true),
    ("i8-quotient", "%fx26-i8-quotient", true),
    ("i8-remainder", "%fx26-i8-remainder", true),
    ("i8-and", "%fx26-i8-and", true),
    ("i8-or", "%fx26-i8-or", true),
    ("i8-xor", "%fx26-i8-xor", true),
    ("i8<", "%fx26-i8<", true),
    ("i8<=", "%fx26-i8<=", true),
    ("i8>", "%fx26-i8>", true),
    ("i8>=", "%fx26-i8>=", true),
    ("i8=", "%fx26-i8=", true),
    ("i8-shl", "%fx26-i8-shl", true),
    ("i8-shr", "%fx26-i8-shr", true),
    ("i8-not", "%fx26-i8-not", true),
    ("int->i8", "%fx26-int->i8", true),
    ("i8->int", "%fx26-i8->int", true),
    ("u8+", "%fx26-u8+", true),
    ("u8-", "%fx26-u8-", true),
    ("u8*", "%fx26-u8*", true),
    ("u8-quotient", "%fx26-u8-quotient", true),
    ("u8-remainder", "%fx26-u8-remainder", true),
    ("u8-and", "%fx26-u8-and", true),
    ("u8-or", "%fx26-u8-or", true),
    ("u8-xor", "%fx26-u8-xor", true),
    ("u8<", "%fx26-u8<", true),
    ("u8<=", "%fx26-u8<=", true),
    ("u8>", "%fx26-u8>", true),
    ("u8>=", "%fx26-u8>=", true),
    ("u8=", "%fx26-u8=", true),
    ("u8-shl", "%fx26-u8-shl", true),
    ("u8-shr", "%fx26-u8-shr", true),
    ("u8-not", "%fx26-u8-not", true),
    ("int->u8", "%fx26-int->u8", true),
    ("u8->int", "%fx26-u8->int", true),
    ("i32+", "%fx26-i32+", true),
    ("i32-", "%fx26-i32-", true),
    ("i32*", "%fx26-i32*", true),
    ("i32-quotient", "%fx26-i32-quotient", true),
    ("i32-remainder", "%fx26-i32-remainder", true),
    ("bitwise-and", "%fx26-bitwise-and", false),
    ("bitwise-ior", "%fx26-bitwise-ior", false),
    ("bitwise-xor", "%fx26-bitwise-xor", false),
    ("bitwise-not", "%fx26-bitwise-not", false),
    ("arithmetic-shift", "%fx26-arithmetic-shift", false),
    ("i32-and", "%fx26-i32-and", true),
    ("i32-or", "%fx26-i32-or", true),
    ("i32-xor", "%fx26-i32-xor", true),
    ("i32<", "%fx26-i32<", true),
    ("i32<=", "%fx26-i32<=", true),
    ("i32>", "%fx26-i32>", true),
    ("i32>=", "%fx26-i32>=", true),
    ("i32=", "%fx26-i32=", true),
    ("i32-shl", "%fx26-i32-shl", true),
    ("i32-shr", "%fx26-i32-shr", true),
    ("i32-not", "%fx26-i32-not", true),
    ("int->i32", "%fx26-int->i32", true),
    ("i32->int", "%fx26-i32->int", true),
    ("u32+", "%fx26-u32+", true),
    ("u32-", "%fx26-u32-", true),
    ("u32*", "%fx26-u32*", true),
    ("u32-quotient", "%fx26-u32-quotient", true),
    ("u32-remainder", "%fx26-u32-remainder", true),
    ("u32-and", "%fx26-u32-and", true),
    ("u32-or", "%fx26-u32-or", true),
    ("u32-xor", "%fx26-u32-xor", true),
    ("u32<", "%fx26-u32<", true),
    ("u32<=", "%fx26-u32<=", true),
    ("u32>", "%fx26-u32>", true),
    ("u32>=", "%fx26-u32>=", true),
    ("u32=", "%fx26-u32=", true),
    ("u32-shl", "%fx26-u32-shl", true),
    ("u32-shr", "%fx26-u32-shr", true),
    ("u32-not", "%fx26-u32-not", true),
    ("int->u32", "%fx26-int->u32", true),
    ("u32->int", "%fx26-u32->int", true),
    ("i64+", "%fx26-i64+", true),
    ("i64-", "%fx26-i64-", true),
    ("i64*", "%fx26-i64*", true),
    ("i64-quotient", "%fx26-i64-quotient", true),
    ("i64-remainder", "%fx26-i64-remainder", true),
    ("i64-and", "%fx26-i64-and", true),
    ("i64-or", "%fx26-i64-or", true),
    ("i64-xor", "%fx26-i64-xor", true),
    ("i64<", "%fx26-i64<", true),
    ("i64<=", "%fx26-i64<=", true),
    ("i64>", "%fx26-i64>", true),
    ("i64>=", "%fx26-i64>=", true),
    ("i64=", "%fx26-i64=", true),
    ("i64-shl", "%fx26-i64-shl", true),
    ("i64-shr", "%fx26-i64-shr", true),
    ("i64-not", "%fx26-i64-not", true),
    ("int->i64", "%fx26-int->i64", true),
    ("i64->int", "%fx26-i64->int", true),
    ("u64+", "%fx26-u64+", true),
    ("u64-", "%fx26-u64-", true),
    ("u64*", "%fx26-u64*", true),
    ("u64-quotient", "%fx26-u64-quotient", true),
    ("u64-remainder", "%fx26-u64-remainder", true),
    ("u64-and", "%fx26-u64-and", true),
    ("u64-or", "%fx26-u64-or", true),
    ("u64-xor", "%fx26-u64-xor", true),
    ("u64<", "%fx26-u64<", true),
    ("u64<=", "%fx26-u64<=", true),
    ("u64>", "%fx26-u64>", true),
    ("u64>=", "%fx26-u64>=", true),
    ("u64=", "%fx26-u64=", true),
    ("u64-shl", "%fx26-u64-shl", true),
    ("u64-shr", "%fx26-u64-shr", true),
    ("u64-not", "%fx26-u64-not", true),
    ("int->u64", "%fx26-int->u64", true),
    ("u64->int", "%fx26-u64->int", true),
    ("%vlambda", "%fx26-vlambda", false),
    ("list", "list", true),
    ("apply", "%fx26-apply", false),
    ("string-compare", "%fx26-string-compare", true),
    ("string-search", "%fx26-string-search", true),
    ("symbol-compare", "%fx26-symbol-compare", true),
    ("string-ci=?", "%fx26-string-ci=?", false),
    ("string-downcase", "%fx26-string-downcase", false),
    ("char->string", "string", false),
    ("list->string", "list->string", true),
    ("string->list", "string->list", true),
    ("reverse", "reverse", true),
    ("remainder", "%fx26-remainder", false),
    ("zero?", "%fx26-zero?", false),
    ("max", "%fx26-max", false),
    ("min", "%fx26-min", false),
    ("bool=?", "eq?", false),
    ("char<?", "%fx26-char<?", false),
    ("char<=?", "%fx26-char<=?", false),
    ("char>?", "%fx26-char>?", false),
    ("char>=?", "%fx26-char>=?", false),
    ("char-upcase", "char-upcase", true),
    ("string<?", "%fx26-string<?", false),
    ("string<=?", "%fx26-string<=?", false),
    ("string>?", "%fx26-string>?", false),
    ("string>=?", "%fx26-string>=?", false),
    ("error", "%fx26-error", false),
    ("assert", "%fx26-assert", false),
    ("assume", "%fx26-assume", false),
    ("append", "append", true),
    // What `append`'s and `string-append`'s values apply to their list of
    // arguments (`Compiler::vsubr_list_op`); named by no program.
    ("%append-list", "%fx26-append-list", false),
    ("%string-append-list", "%fx26-string-append-list", false),
    ("list-length", "length", true),
    ("array->list", "%fx26-array->list", false),
    ("list->array", "%fx26-list->array", false),
    ("parse-number", "%fx26-parse-number", false),
    ("parse-nat", "%fx26-parse-nat", false),
    ("datum-list", "%fx26-list-copy", false),
    ("datum-dotted", "append", false),
    ("datum-list->vector", "list->vector", false),
    ("datum-vector->list", "vector->list", false),
    ("datum-list->bytevector", "%fx26-bytevector", false),
    ("datum-byte?", "%fx26-byte?", false),
    ("datum-bytevector-length", "bytevector-length", true),
    ("datum-bytevector-ref", "bytevector-u8-ref", true),
    ("datum-rational?", "rational?", true),
    ("datum-numerator", "%numerator", false),
    ("datum-denominator", "%denominator", false),
    ("datum-proper-list?", "%fx26-list?", false),
    ("acyclic?", "%fx26-acyclic?", false),
    ("certify-acyclic", "%fx26-identity", false),
    ("nat?", "%fx26-nat?", false),
    ("certify-nat", "%fx26-identity", false),
    ("length-is?", "%fx26-length-is?", false),
    ("certify-length", "%fx26-first", false),
    ("datum-int?", "%fx26-fixnum?", false),
    ("int->string", "number->string", false),
    ("string->symbol", "string->symbol", true),
    ("symbol->string", "symbol->string", true),
    ("gensym", "%fx26-gensym", false),
    ("gensym?", "%fx26-gensym?", true),
    ("symbol=?", "eq?", false),
    ("symbol->keyword", "%fx26-symbol->keyword", false),
    ("keyword->symbol", "%fx26-keyword->symbol", false),
    ("%identity-of", "%fx26-identity-of", false),
    ("%place-of", "%fx26-heap-place", false),
    ("blobref-owner", "%suffix-ref-owner", true),
    ("blobref-offset", "%suffix-ref-offset", true),
    ("%data->bytes", "%fx26-data->bytes", false),
    ("%bytes->data", "%fx26-bytes->data", false),
    ("%mapping->file", "%fx26-mapping->file", false),
    ("%mmap-mapping-file", "%fx26-mmap-mapping-file", false),
    ("%mmap-mapping-store", "%fx26-mmap-mapping-store", false),
    ("%mapping-store-add!", "%fx26-mapping-store-add!", false),
    ("%mapping-store-merge!", "%fx26-mapping-store-merge!", false),
    ("%mapping-store-commit!", "%fx26-mapping-store-commit!", false),
    ("%mapping-store-publish!", "%fx26-mapping-store-publish!", false),
    ("equal?", "%fx26-equal?", false),
    ("eqv-by?", "%fx26-eqv-by?", false),
    ("%eqv?", "%fx26-eqv-by?", false),
    ("rep-named", "%fx26-rep-named", false),
    ("display/type", "%fx26-display", false),
    ("write/type", "%fx26-write", false),
    ("make-mapping", "%fx26-make-eqtable", false),
    ("mapping-ref", "%fx26-eqtable-ref", false),
    ("mapping-has?", "%fx26-eqtable-has?", false),
    ("mapping-count", "%fx26-eqtable-count", false),
    ("mapping-set!", "%fx26-eqtable-set!", false),
    ("mapping-delete!", "%fx26-eqtable-delete!", false),
    ("mapping-lookup", "%fx26-mapping-lookup", false),
    ("mapping-clear!", "%fx26-mapping-clear!", false),
    ("%mapping-entry", "%fx26-mapping-entry", false),
    ("%mapping-entry-value", "%fx26-mapping-entry-value", false),
    ("%mapping-entry-set!", "%fx26-mapping-entry-set!", false),
    ("mapping-walk", "%fx26-mapping-walk", false),
    ("mapping-walk-next!", "%fx26-mapping-walk-next!", false),
    ("mapping-walk-key", "%fx26-mapping-walk-key", false),
    ("mapping-walk-value", "%fx26-mapping-walk-value", false),
    ("make-ordered-mapping", "%fx26-make-ordered-eqtable", false),
    ("ordered-mapping->mapping", "%fx26-ordered-mapping->mapping", false),
    ("eq?", "eq?", true),
    ("string-hash", "%string-hash", false),
    ("symbol-name-hash", "%symbol-hash", false),
    ("make-array", "%fx26-make-array", false),
    ("array-ref", "%fx26-array-ref", false),
    ("array-set!", "%fx26-array-set!", false),
    ("array-length", "%fx26-array-length", false),
    ("make-icell", "%fx26-make-icell", false),
    ("%processes:make-local-icell", "%fx26-make-icell", false),
    ("icell-put!", "%fx26-icell-put!", false),
    ("icell-get", "%fx26-icell-get", false),
    ("flush", "%fx26-flush", false),
    ("make-word", "%make-word", false),
    ("set-register-twin", "%set-register-twin", false),
    ("set-register-twin-at", "%set-register-twin", false),
    ("provenance-id", "%provenance-id", false),
    ("tword-fields", "%tword-fields", false),
    ("disassemble", "%disassemble", false),
    ("tword-int?", "%tword-fixnum?", false),
    ("tword-int", "%tword-int", false),
    ("tword-bits", "%tword-bits", false),
    ("wcell-routine", "%fx26-identity", false),
    ("wcell-int", "%fx26-identity", false),
    ("wcell-bool", "%fx26-identity", false),
    ("wcell-string", "%fx26-identity", false),
    ("wcell-char", "%fx26-identity", false),
    ("wcell-f64", "%fx26-identity", false),
    ("wcell-symbol", "%fx26-identity", false),
    ("wcell-unit", "%fx26-unit-cell", false),
    ("wcell-word", "%fx26-identity", false),
    ("wcell-global", "%fx26-identity", false),
    ("wcell-self", "%default-object", false),
    ("wcell-nil", "%fx26-nil-cell", false),
    ("wcell-sum", "%fx26-sum-cell", false),
    ("wcell-pair", "%fx26-pair-cell", false),
    ("wcell-interned", "%fx26-intern-datum", false),
    ("%keys-plan", "%fx26-keys-plan", false),
    ("%written", "%fx26-written", false),
    ("wcell-datum", "%fx26-identity", false),
    ("wcell-closure", "%fx26-closure-cell", false),
    ("close-over-word!", "%fx26-close-over-word!", false),
    ("wcell-product", "%fx26-product-cell", false),
    ("make-global", "%fx26-make-global", false),
    ("wglobal-writes", "%fx26-global-writes", false),
    ("wglobal-name", "%fx26-global-name", false),
    ("wglobal=?", "eq?", false),
    ("runtime-primitive", "%runtime-primitive", false),
    ("runtime-primitive-arity", "%runtime-primitive-arity", false),
    ("make-continuation-prompt-tag", "%fx26-make-prompt-tag", false),
    ("abort-current-continuation", "%fx26-abort", false),
    // An escape-only tag is a prompt tag at run time (`TODO.md` §89).
    ("make-escape-tag", "%fx26-make-prompt-tag", false),
    ("escape", "%fx26-abort", false),
    ("call-with-composable-continuation", "%fx26-call/comp", false),
    ("call-with-oneshot-continuation", "%fx26-call/one", false),
    ("make-continuation-mark-key", "%fx26-make-mark-key", false),
    ("%sched", "%fx26-sched", false),
    ("with-mark", "%fx26-with-mark", false),
    ("first-mark", "%fx26-first-mark", false),
    ("current-marks", "%fx26-current-marks", false),
    ("marks-of", "%fx26-marks-of", false),
    ("%syscall-require", "%fx26-syscall-require", true),
    ("%syscall-available?", "%fx26-syscall-available?", true),
    ("%syscall0", "%fx26-syscall", true),
    ("%syscall1", "%fx26-syscall", true),
    ("%syscall2", "%fx26-syscall", true),
    ("%syscall3", "%fx26-syscall", true),
    ("%syscall4", "%fx26-syscall", true),
    ("%syscall5", "%fx26-syscall", true),
    ("%syscall6", "%fx26-syscall", true),
    ("dump-heap!", "%fx26-dump-heap", false),
    ("rep-of-nodes", "%fx26-rep-of-nodes", false),
    ("rep-nodes", "%fx26-rep-nodes", false),
    ("rep-cell", "%fx26-rep-cell", false),
    ("%reify-rep", "%fx26-reify-rep", false),
];

/// The FX-26 copy of what [`STANDARD`] says the compiler written in FX-26
/// can use: for each standard name the lowering runs as a runtime primitive
/// the cellular machine can call (`prim`), that primitive; for one it runs
/// as the identity, `%fx26-identity`. `src/standard.fx` is this, and a test
/// keeps it so.
pub fn standard_fx26_module() -> String {
    // The definition's head, whose `case` the clauses below complete: not
    // a whole FX-26 file, so not named as one.
    // By length first: a `cond` of a few hundred `string=?` was a tenth of
    // the front end's compiling (`TODO.md` §43). In the table's order
    // within a length, so the first of a name still wins.
    let mut out = String::from(include_str!("standard-head.part"));
    let mut by_len: std::collections::BTreeMap<usize, Vec<(&str, &str)>> = std::collections::BTreeMap::new();
    for (fx, scheme, _) in STANDARD {
        if *scheme == "%fx26-identity" || fixpt_engine::cellular::runtime_primitive(scheme).is_some() {
            by_len.entry(fx.chars().count()).or_default().push((fx, scheme));
        }
    }
    for (len, names) in by_len {
        out.push_str(&format!("      (({len})\n       (case n\n"));
        let mut seen = fixpt_hash::HashSet::default();
        for (fx, scheme) in names {
            // A `case`'s data are distinct: the first of a name, as the
            // `cond` it was took.
            if seen.insert(fx) {
                out.push_str(&format!("         (({fx:?}) {scheme:?})\n"));
            }
        }
        out.push_str("         (else \"\")))\n");
    }
    out.push_str("      (else \"\")))))\n");
    out
}

/// The Scheme names of a program's top-level definitions.
#[derive(Debug, Clone)]
pub struct Globals {
    /// What every one of them starts with: `fx:`, unless the program is to
    /// share a Scheme session with another FX-26 program and keep out of its
    /// way — the eager reader loaded beside the REPL's user program.
    prefix: String,
    /// The current global for each name.
    current: HashMap<Sym, String>,
    /// How many times each name has been defined.
    defined: HashMap<Sym, usize>,
    /// Names whose next definition keeps their global (`keep_next`).
    keep: Vec<Sym>,
}

impl Default for Globals {
    fn default() -> Globals {
        Globals::with_prefix("fx:")
    }
}

impl Globals {
    pub fn with_prefix(prefix: &str) -> Globals {
        Globals { prefix: prefix.to_string(), current: HashMap::default(), defined: HashMap::default(), keep: Vec::new() }
    }

    /// The next definition of `name` keeps the global it has: every use of
    /// it, before and after, sees the new value (a redefinition of a type
    /// its users can take; `Fx26Session`'s redefinition).
    pub fn keep_next(&mut self, name: Sym) {
        self.keep.push(name);
    }

    /// The global a new definition of `name` gets, which becomes the one
    /// later uses of `name` refer to: a new one, unless `keep_next` asked
    /// for the one it has.
    pub fn define(&mut self, c: &Checker, name: Sym) -> String {
        if let Some(k) = self.keep.iter().position(|n| *n == name) {
            self.keep.remove(k);
            if let Some(g) = self.current.get(&name) {
                return g.clone();
            }
        }
        let n = self.defined.entry(name).or_insert(0);
        *n += 1;
        let base = format!("{}{}", self.prefix, c.interner.name(name));
        let global = if *n == 1 { base } else { format!("{base}:{n}") };
        self.current.insert(name, global.clone());
        global
    }

    pub fn get(&self, name: Sym) -> Option<&str> {
        self.current.get(&name).map(String::as_str)
    }
}

pub struct Lowerer<'a> {
    pub(crate) c: &'a Checker,
    globals: &'a Globals,
    /// Names bound by an enclosing `lambda`, `let` or `letrec`.
    pub(crate) locals: Vec<Sym>,
    /// Cost predictions' check mode (`lower_cost`).
    pub(crate) cp: crate::lower_cost::CpState,
}

impl<'a> Lowerer<'a> {
    fn new(c: &'a Checker, globals: &'a Globals) -> Lowerer<'a> {
        let cp = crate::lower_cost::CpState::new(c.predictions.check, c.predictions.fuel);
        Lowerer { c, globals, locals: Vec::new(), cp }
    }
}

/// Lower one checked expression.
pub fn lower(c: &Checker, globals: &Globals, e: ExpId) -> Sx {
    Lowerer::new(c, globals).go(e)
}

/// Lower the values of a top-level definition's bindings, `members`, each
/// lambda that refers to the group's globals: in check mode, its loops
/// counted (`lower_cost`).
pub fn lower_definitions(c: &Checker, globals: &Globals, members: &[(Sym, ExpId)]) -> Vec<Sx> {
    let mut l = Lowerer::new(c, globals);
    if l.cp.on.is_none() {
        return members.iter().map(|(_, e)| l.go(*e)).collect();
    }
    l.cp.enclosing = members.first().map(|(n, _)| *n);
    // Each global's value, found from calls by name (`Lowerer::callee`).
    for (n, e) in members {
        c.predictions.global_values.lock().expect("globals").insert(*n, c.arena.span_of(*e));
    }
    l.cp_inits(members)
}

/// `(binding init)`, a `let`'s.
fn binding(name: Sx, init: Sx) -> Sx {
    Sx::List(vec![name, init])
}

impl Lowerer<'_> {
    /// A local's Scheme name: of a prefix of its own, never a global's
    /// (`Globals`), so that no local shadows a global in Scheme that
    /// `(with #%toplevel n)` names past it.
    pub(crate) fn local(&self, s: Sym) -> Sx {
        Sx::sym(format!("fx.{}", self.c.interner.name(s)))
    }

    fn var(&self, s: Sym) -> Sx {
        if self.locals.contains(&s) {
            return self.local(s);
        }
        if let Some(g) = self.globals.get(s) {
            return Sx::sym(g);
        }
        self.standard_var(s)
    }

    /// The standard binding of `s`, whatever binds `s` here.
    fn standard_var(&self, s: Sym) -> Sx {
        let name = self.c.interner.name(s);
        match STANDARD.iter().find(|(n, _, _)| *n == name) {
            // The empty list is the one that is not a name.
            Some((_, "'()", _)) => Sx::quote(Sx::List(Vec::new())),
            // `stage` lowered checks and lowers its code itself (`stage.rs`),
            // and a session's steps (`sessions.rs`).
            Some(("%stage", _, _)) => Sx::sym("%fx26-stage-lowered"),
            Some(("%session-check", _, _)) => Sx::sym("%fx26-session-check-lowered"),
            Some(("%session-ready", _, _)) => Sx::sym("%fx26-session-ready-lowered"),
            Some(("%session-committed!", _, _)) => Sx::sym("%fx26-session-committed-lowered"),
            Some((_, scheme, _)) => Sx::sym(*scheme),
            // Checked code names nothing else; keep it visible if it does.
            None => Sx::sym(format!("{}{name}", self.globals.prefix)),
        }
    }

    /// A module's items, a `letrec*` of them all (`crate::modorder`), then
    /// the product of its values, `vals` gathering their names.
    fn module_items(&mut self, items: &[crate::ast::ModItem], vals: &mut Vec<Sym>) -> Sx {
        use crate::ast::ModItem;
        for item in items {
            match item {
                ModItem::Desc { .. } => {}
                ModItem::Abs { up, down, .. } => self.locals.extend([*up, *down]),
                ModItem::Val { name, .. } => {
                    self.locals.push(*name);
                    vals.push(*name);
                }
                ModItem::Rec(group) => {
                    self.locals.extend(group.iter().map(|(n, _, _)| *n));
                    vals.extend(group.iter().map(|(n, _, _)| *n));
                }
            }
        }
        let identity = || Sx::call("lambda", [Sx::List(vec![Sx::sym("x")]), Sx::sym("x")]);
        let mut bs = Vec::new();
        for item in items {
            match item {
                ModItem::Desc { .. } => {}
                ModItem::Abs { up, down, .. } => {
                    bs.push(binding(self.local(*up), identity()));
                    bs.push(binding(self.local(*down), identity()));
                }
                ModItem::Val { name, init, .. } => {
                    let init = self.go(*init);
                    bs.push(binding(self.local(*name), init));
                }
                ModItem::Rec(group) => {
                    for (n, _, init) in group {
                        let init = self.go(*init);
                        bs.push(binding(self.local(*n), init));
                    }
                }
            }
        }
        let fields: Vec<Sx> = vals.iter().map(|n| self.var(*n)).collect();
        Sx::call("letrec*", [Sx::List(bs), Sx::call("%fx26-product", fields)])
    }

    /// Constant `x`, a quote's (`Exp::Quote`), as Scheme data: what the
    /// compilers make once (`quote_value`, `c-quote-cell`).
    fn datum_sx(&self, x: &crate::heap_syn::Form) -> Sx {
        self.c.syn_ref(|c| crate::sx::datum_sx(x.get(), &c.interner))
    }

    pub(crate) fn body(&mut self, bound: &[Sym], e: ExpId) -> Sx {
        let depth = self.locals.len();
        self.locals.extend_from_slice(bound);
        let out = self.go(e);
        self.locals.truncate(depth);
        out
    }

    pub(crate) fn go(&mut self, e: ExpId) -> Sx {
        let checked = if self.cp.on.is_some() { self.cp_go(e) } else { None };
        let code = if let Some(code) = checked { code } else { match self.c.arena.exp_at(e).clone() {
            Exp::Var(s) => match self.cp_size(s) {
                Some(size) => size,
                None => self.var(s),
            },
            Exp::Int(n) => Sx::int(n),
            Exp::Bool(b) => Sx::Bool(b),
            Exp::Str(s) => Sx::Str(s.to_string()),
            Exp::Symbol(s) => Sx::quote(Sx::sym(self.c.interner.name(s))),
            // A quote's constant (TODO §229), interned as each compiler
            // interns it (`quote_value`).
            Exp::Quote { datum, .. } => Sx::call("%fx26-intern-datum", [Sx::quote(self.datum_sx(&datum))]),
            Exp::Float(x) => Sx::Float(x),
            Exp::Char(c) => Sx::Char(c),
            Exp::Unit => Sx::sym("%fx26-unit"),
            // A value made where it was checked (`TODO.md` §360): its datum,
            // noted at it, as `%identity-of` gives it.
            Exp::Materialize { .. } => {
                let (_, q) = *self.c.facts.shown.get(&e).expect("checked: a materialized value's datum noted");
                Sx::call("%fx26-identity-of", [self.go(q)])
            }
            Exp::Lambda { params, body } => {
                let names: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
                let ps: Vec<Sx> = names.iter().map(|n| self.local(*n)).collect();
                Sx::call("lambda", [Sx::List(ps), self.body(&names, body)])
            }
            Exp::App { fun, args } => {
                // `(string->symbol "name")`: the quote `'name`
                // (`cellular::symbol_literal`).
                if let Some(t) = self.c.facts.standard_operator.get(&e).and_then(|s| crate::cellular::symbol_literal(self.c, self.c.interner.name(*s), &args)) {
                    return Sx::quote(Sx::sym(&t));
                }
                // `equal?` and `eqv?` as their operands say they run
                // (`cellular::run_as`): `eq?`, `=`, `string=?` and so on,
                // as each is lowered, `eqv?`'s witness left out.
                let run_as = self.c.facts.standard_operator.get(&e).and_then(|s| {
                    let name = self.c.interner.name(*s).to_string();
                    let ran = matches!(name.as_str(), "equal?" | "%eqv?").then(|| crate::cellular::run_as(self.c, e, name.clone(), &args));
                    ran.filter(|(r, ran)| *r != name || ran.len() != args.len())
                });
                let lowered = run_as.as_ref().and_then(|(n, ran)| STANDARD.iter().find(|(m, _, _)| m == n).map(|(_, l, _)| (Sx::sym(*l), ran.to_vec())));
                let (head, args) = match lowered {
                    Some((l, ran)) => (l, ran),
                    None => (self.go(fun), args),
                };
                let mut parts = vec![head];
                parts.extend(args.iter().map(|a| self.go(*a)));
                Sx::List(parts)
            }
            // Regions are erased: a `letrena`'s or `letreap`'s allocation is the heap's.
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } => self.go(body),
            // Regions are erased here: the closure is the heap's.
            Exp::RLambda { lambda, .. } => self.go(lambda),
            // A region's name is its handle, the region left however the
            // body is, by a return or an escape: a `dynamic-wind`'s after
            // (the checker lets no body of a region be resumed, so its
            // before never runs again).
            Exp::LetRegion { form, region, body } => {
                let n = self.c.arena.dvar_name(region);
                let Some(enter) = form.enter() else {
                    // A region for analysis only: nothing at run time.
                    return self.go(body);
                };
                let l = self.local(n);
                let b = self.body(&[n], body);
                let thunk = |x: Sx| Sx::call("lambda", [Sx::List(Vec::new()), x]);
                Sx::call(
                    "let",
                    [
                        Sx::List(vec![binding(l.clone(), Sx::call(enter, []))]),
                        Sx::call("dynamic-wind", [thunk(Sx::Bool(false)), thunk(b), thunk(Sx::call("%region-exit", [l, Sx::Bool(false)]))]),
                    ],
                )
            }
            Exp::The { exp, .. } | Exp::Convention { exp, .. } => self.go(exp),
            Exp::If { test, then, els } => Sx::call("if", [self.go(test), self.go(then), self.go(els)]),
            Exp::Letrec { bindings, body } => {
                let names: Vec<Sym> = bindings.iter().map(|(n, _, _)| *n).collect();
                let depth = self.locals.len();
                self.locals.extend_from_slice(&names);
                let bs: Vec<Sx> = bindings.iter().map(|(n, _, init)| binding(self.local(*n), self.go(*init))).collect();
                let b = self.go(body);
                self.locals.truncate(depth);
                Sx::call("letrec*", [Sx::List(bs), b])
            }
            Exp::Let { bindings, body } => {
                let bs: Vec<Sx> = bindings.iter().map(|(n, init)| binding(self.local(*n), self.go(*init))).collect();
                let names: Vec<Sym> = bindings.iter().map(|(n, _)| *n).collect();
                Sx::call("let", [Sx::List(bs), self.body(&names, body)])
            }
            Exp::Begin(items) => Sx::call("begin", items.iter().map(|i| self.go(*i)).collect::<Vec<_>>()),
            // The place, then the sum or product as `%make-frozen`'s
            // operands, made there; or a pair, `rcons`'s.
            // A field made in the heap, as its type says: as any.
            Exp::Bloblet { op: BlobletOp::Placed | BlobletOp::PlacedField, args } if self.c.facts.datum.get(&e) == Some(&Datum::InHeap) => self.go(args[1]),
            Exp::Bloblet { op: BlobletOp::Placed | BlobletOp::PlacedField, args } => {
                let place = self.go(args[0]);
                match self.c.arena.exp_at(args[1]).clone() {
                    Exp::Sum(tag, x) => {
                        let tag = Sx::quote(Sx::sym(self.c.interner.name(tag)));
                        Sx::call("%region-make-frozen", [place, Sx::int(36), tag, self.go(x)])
                    }
                    Exp::Product(fields) => {
                        let mut ops = vec![place, Sx::int(37)];
                        ops.extend(fields.iter().map(|(_, x)| self.go(*x)));
                        Sx::call("%region-make-frozen", ops)
                    }
                    // A pair, as `rcons`'s.
                    Exp::App { args: xs, .. } => Sx::call("%region-cons", [place, self.go(xs[0]), self.go(xs[1])]),
                    _ => unreachable!("placing-in places sums, products and pairs"),
                }
            }
            Exp::Bloblet { op, args } => {
                let mut a: Vec<Sx> = args.iter().map(|x| self.go(*x)).collect();
                let mut take = || a.remove(0);
                let operand = |l: &Self| Sx::int(l.c.facts.operand(e).expect("checked") as i64);
                // Field `i` is the object model's field `i + 2`, after the
                // trailer.
                match op {
                    BlobletOp::Make => Sx::call("%make-bloblet", std::mem::take(&mut a)),
                    BlobletOp::RMake => Sx::call("%region-make-bloblet", std::mem::take(&mut a)),
                    BlobletOp::Placed | BlobletOp::PlacedField => unreachable!("lowered above"),
                    BlobletOp::Ref(i) => Sx::call("%bloblet-ref", [take(), Sx::int(i as i64 + 2)]),
                    BlobletOp::Set(i) => {
                        let (x, v) = (take(), take());
                        Sx::call("%fx26-bloblet-set!", [x, Sx::int(i as i64 + 2), v])
                    }
                    BlobletOp::Freeze => Sx::call("%fx26-bloblet-freeze", [take()]),
                    BlobletOp::Byte => Sx::call("%bloblet-byte", std::mem::take(&mut a)),
                    BlobletOp::SetByte => Sx::call("%fx26-bloblet-set-byte!", std::mem::take(&mut a)),
                    BlobletOp::Bytes => Sx::call("%bloblet-bytes", [take()]),
                    // A new blobref, its flat's bytes checked in the suffix
                    // (`Checker::blobref_rule`): one byte already is.
                    BlobletOp::RefAt | BlobletOp::RefAdd => {
                        let name = if op == BlobletOp::RefAt { "%suffix-ref" } else { "%suffix-ref+" };
                        let r = Sx::call(name, std::mem::take(&mut a));
                        match self.c.facts.datum.get(&e) {
                            Some(&Datum::Fits(size)) if size > 1 => Sx::call("%fx26-suffix-fits", [r, Sx::int(size as i64)]),
                            _ => r,
                        }
                    }
                    BlobletOp::RefOwner => Sx::call("%suffix-ref-owner", [take()]),
                    BlobletOp::RefOffset => Sx::call("%suffix-ref-offset", [take()]),
                    // The scalar's layout, as the checker found it.
                    BlobletOp::RefGet => Sx::call("%fx26-suffix-ref-get", [take(), operand(self)]),
                    BlobletOp::RefLength => Sx::call("%fx26-suffix-ref-length", [take(), operand(self)]),
                    BlobletOp::RefIndex => {
                        let (x, i) = (take(), take());
                        Sx::call("%fx26-suffix-ref-index", [x, i, operand(self)])
                    }
                    // The flat sum's layout, as the checker found it.
                    BlobletOp::RefVariant => {
                        let (x, v) = (take(), take());
                        Sx::call("%fx26-flat-variant!", [x, operand(self), v])
                    }
                    BlobletOp::RefSet => {
                        let (x, v) = (take(), take());
                        Sx::call("%fx26-suffix-ref-set!", [x, operand(self), v])
                    }
                }
            }
            // Immutable data is a frozen bloblet: a product's fields in
            // order; a sum's tag, as a symbol, and its value.
            Exp::Product(fields) => Sx::call("%fx26-product", fields.iter().map(|(_, x)| self.go(*x)).collect::<Vec<_>>()),
            // A module is a product of its values, in order; its own
            // conversions the identity (`docs/research/first-class-modules.md`).
            Exp::Module(items) => {
                let depth = self.locals.len();
                let out = self.module_items(&items, &mut Vec::new());
                self.locals.truncate(depth);
                out
            }
            // `with`: the module's values the body names, by position, as
            // locals.
            // `(with #%fx n)`: the standard `n` (`TODO.md` §46).
            Exp::With { module, body } if self.c.is_fx_module(module) => match *self.c.arena.exp_at(body) {
                Exp::Var(n) => self.standard_var(n),
                _ => unreachable!("checked: `(with #%fx name)`"),
            },
            // `(with #%toplevel n)`: the top level's `n`, whatever binds `n`
            // here: the program's global, else the standard binding
            // (`typed-macros.md`, item 5).
            Exp::With { module, body } if self.c.is_toplevel_module(module) => match *self.c.arena.exp_at(body) {
                Exp::Var(n) => match self.globals.get(n) {
                    Some(g) => Sx::sym(g),
                    None => self.standard_var(n),
                },
                _ => unreachable!("checked: `(with #%toplevel name)`"),
            },
            Exp::With { module, body } => {
                let used = self.c.facts.with_vals.get(&e).cloned().unwrap_or_default();
                let m = self.var(module);
                let bs: Vec<Sx> =
                    used.iter().map(|(n, i)| binding(self.local(*n), Sx::call("%bloblet-ref", [m.clone(), Sx::int(*i as i64 + 2)]))).collect();
                let names: Vec<Sym> = used.iter().map(|(n, _)| *n).collect();
                Sx::call("let", [Sx::List(bs), self.body(&names, body)])
            }
            Exp::Extract(x, _) => match self.c.facts.datum[&e] {
                // A blobref's field: one at its offset.
                Datum::BlobrefField(at) => Sx::call("%suffix-ref+", [self.go(x), Sx::int(at as i64)]),
                Datum::Field(i) => Sx::call("%bloblet-ref", [self.go(x), Sx::int(i as i64 + 2)]),
                d => unreachable!("an extract's datum is a field: {d:?}"),
            },
            Exp::Sum(tag, x) => Sx::call("%fx26-sum", [Sx::quote(Sx::sym(self.c.interner.name(tag))), self.go(x)]),
            // A blobref to a flat sum: its tag read once, as a label; each
            // arm given a blobref to the variant (`TODO.md` §77).
            Exp::TagCase { scrutinee, arms, els } if let Some(&Datum::Layout(code)) = self.c.facts.datum.get(&e) => {
                let s = self.go(scrutinee);
                let (tc, tag) = (Sx::sym("%fx26-tc"), Sx::sym("%fx26-tag"));
                let mut out = match els {
                    Some((y, body)) => Sx::call("let", [Sx::List(vec![binding(self.local(y), tc.clone())]), self.body(&[y], body)]),
                    None => Sx::call("%fx26-flat-no-arm", [tag.clone()]),
                };
                for arm in arms.iter().rev() {
                    let ArmBind::Value(x) = &arm.bind else { unreachable!("checked") };
                    let body = self.body(&[*x], arm.body);
                    let variant = Sx::call("%suffix-ref+", [tc.clone(), Sx::int((code >> 8) as i64)]);
                    out = Sx::call(
                        "if",
                        [
                            Sx::call("eq?", [tag.clone(), flat_label(self.c.interner.name(arm.tag), code)]),
                            Sx::call("let", [Sx::List(vec![binding(self.local(*x), variant)]), body]),
                            out,
                        ],
                    );
                }
                let read = Sx::call("%fx26-flat-tag", [tc.clone(), Sx::int(code as i64)]);
                Sx::call("let*", [Sx::List(vec![binding(tc, s), binding(tag, read)]), out])
            }
            Exp::TagCase { scrutinee, arms, els } => {
                let s = self.go(scrutinee);
                // On the standard `mapping-lookup`'s call: the entry it
                // would make a sum of, or `#f`, read in its place, so that
                // it allocates nothing (`TODO.md` §324): its tag, its
                // payload, and the sum only for an `else` that binds it.
                let (s, entry) = match s {
                    Sx::List(v) if v.len() == 3 && v[0] == Sx::sym("%fx26-mapping-lookup") => {
                        let mut v = v;
                        v[0] = Sx::sym("%fx26-mapping-entry");
                        (Sx::List(v), true)
                    }
                    s => (s, false),
                };
                let tc = Sx::sym("%fx26-tc");
                let whole = if entry { Sx::call("%fx26-mapping-entry-sum", [tc.clone()]) } else { tc.clone() };
                let mut out = match els {
                    Some((y, body)) => Sx::call("let", [Sx::List(vec![binding(self.local(y), whole)]), self.body(&[y], body)]),
                    None => Sx::call("%fx26-no-arm", [tc.clone()]),
                };
                let payload = || {
                    if entry {
                        Sx::call("%fx26-mapping-entry-payload", [Sx::sym("%fx26-tc")])
                    } else {
                        Sx::call("%bloblet-ref", [Sx::sym("%fx26-tc"), Sx::int(3)])
                    }
                };
                for arm in arms.iter().rev() {
                    let names = arm.names();
                    let binds: Vec<Sx> = match &arm.bind {
                        ArmBind::Value(x) => vec![binding(self.local(*x), payload())],
                        ArmBind::Fields(xs) => xs
                            .iter()
                            .enumerate()
                            .map(|(i, x)| binding(self.local(*x), Sx::call("%bloblet-ref", [payload(), Sx::int(i as i64 + 2)])))
                            .collect(),
                    };
                    let body = self.body(&names, arm.body);
                    let tag = if entry {
                        Sx::call("%fx26-mapping-entry-tag", [tc.clone()])
                    } else {
                        Sx::call("%bloblet-ref", [tc.clone(), Sx::int(2)])
                    };
                    out = Sx::call(
                        "if",
                        [
                            Sx::call("eq?", [tag, Sx::quote(Sx::sym(self.c.interner.name(arm.tag)))]),
                            Sx::call("let", [Sx::List(binds), body]),
                            out,
                        ],
                    );
                }
                Sx::call("let", [Sx::List(vec![binding(tc, s)]), out])
            }
            Exp::Prompt { tag, body, handler } => {
                let thunk = Sx::call("lambda", [Sx::List(Vec::new()), self.go(body)]);
                Sx::call("call-with-continuation-prompt", [thunk, self.go(tag), self.go(handler)])
            }
        } };
        // A conversion shows where it went; a Scheme procedure is of
        // neither convention, so it gives the procedure back. Only one to
        // the native convention: the engine calls a native closure as it is
        // (`vm.rs`'s `apply`), so a procedure of the program's own convention
        // needs none, and a cellular adapter, which a conversion to it would
        // make of a native closure, is the one procedure the engine cannot
        // call (`TODO.md` §348). Into or out of the other state, always:
        // out of it to `native` where the program asked `cellular` (§352).
        let code = {
            use fixpt_runtime::runtime::convert;
            match self.c.facts.conversion_code(e).map(|k| (k - k % convert::ARITY, k % convert::ARITY)) {
                Some((_, convert::CELLULAR)) | None => code,
                Some((n, convert::HELD_TO_CELLULAR)) => Sx::call("%fx26-convert", [code, Sx::int(n + convert::HELD_TO_NATIVE)]),
                Some((n, to)) => Sx::call("%fx26-convert", [code, Sx::int(n + to)]),
            }
        };
        // A `stage`'s code, with what it is checked against, as the
        // compilers written in FX-26 give it (`n-staged`), and the names of
        // the variables whose evidence the form is given.
        let code = match self.c.facts.staged.get(&e) {
            Some(s) => {
                let fresh = Sx::Str(if s.fresh { "fresh" } else { "" }.to_string());
                Sx::call("%fx26-product", [fresh, code, Sx::Str(s.evidence.join(" ")), staged_rep(s)])
            }
            None => code,
        };
        // A module reshaped: a product of the values the type wanted has.
        let code = match self.c.facts.reshaped.get(&e) {
            Some(at) => {
                let m = || Sx::sym("fx.%reshaped");
                let fields: Vec<Sx> = at
                    .iter()
                    .map(|i| match i.steps() {
                        (k, None) => Sx::call("%bloblet-ref", [m(), Sx::int(k as i64 + 2)]),
                        // A path: a value of the module that is one of its values.
                        (k, Some(j)) => Sx::call("%bloblet-ref", [Sx::call("%bloblet-ref", [m(), Sx::int(k as i64 + 2)]), Sx::int(j as i64 + 2)]),
                    })
                    .collect();
                Sx::call("let", [Sx::List(vec![binding(m(), code)]), Sx::call("%fx26-product", fields)])
            }
            None => code,
        };
        self.annotate(e, code)
    }

    /// Whether evaluating `e` cannot fail, conservatively: a variable, a
    /// constant, a closure made, or an application of a standard
    /// operation that is total (`total_operation`) to such. Anything else,
    /// a call of a program's own procedure among them, may (`DONE.md` §85;
    /// §86 would make this precise, by the debts types discharge).
    fn cannot_fail(&self, e: ExpId) -> bool {
        match self.c.arena.exp_at(e) {
            Exp::Var(_) | Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Lambda { .. } => true,
            // A `plambda` is its body, evaluated once; `the` and `proj` theirs.
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } => self.cannot_fail(*body),
            Exp::App { args, .. } => {
                self.c.facts.standard_operator.get(&e).is_some_and(|s| total_operation(self.c.interner.name(*s)))
                    && args.iter().all(|a| self.cannot_fail(*a))
            }
            _ => false,
        }
    }

    /// Wrap `code` in the claims the checker proved about `e`, if any.
    fn annotate(&self, e: ExpId, code: Sx) -> Sx {
        let facts = &self.c.facts;
        let mut claims = Vec::new();
        let is_app = matches!(self.c.arena.exp_at(e), Exp::App { .. });
        if is_app
            && let Some(s) = facts.standard_operator.get(&e)
        {
            let name = self.c.interner.name(*s);
            if let Some((_, scheme, true)) = STANDARD.iter().find(|(n, _, _)| *n == name) {
                claims.push(Sx::call("integrable", [Sx::sym(*scheme)]));
            }
        }
        let effect = facts.effects.get(&e);
        // `pure` licenses dropping the call when its value is unused, which
        // is sound only if it cannot fail: dropping `(car nil)` turns a run
        // that fails into one that does not (`DONE.md` §85). So only an
        // application that cannot fail, its arguments included, is claimed.
        if is_app && effect.is_some_and(|x| x.is_pure()) && self.cannot_fail(e) {
            claims.push(Sx::call("pure", []));
        }
        if facts.no_escape.contains(&e) {
            claims.push(Sx::call("no-escape", []));
        }
        if claims.is_empty() {
            return code;
        }
        let because = effect.map(|x| self.c.show_effect(x)).unwrap_or_default();
        claims.insert(0, Sx::sym("%fx-note"));
        claims.extend([Sx::call("basis", [Sx::sym("checked")]), Sx::call("because", [Sx::Str(because)])]);
        Sx::call("begin", [Sx::quote(Sx::List(claims)), code])
    }
}

/// A flat sum's label as the lowering writes it: a number as it is, where
/// the sum's key is numeric (`code`'s bit 3), else a quoted symbol.
fn flat_label(name: &str, code: usize) -> Sx {
    if code & 8 != 0 { Sx::int(name.parse::<i64>().expect("a numeric label")) } else { Sx::quote(Sx::sym(name)) }
}

/// A `stage`'s or a `reify-…`'s rep (`Staged::rep`), as lowered code makes
/// it: from its binary form in hex (`%fx26-rep-of-hex`); `#f` if none.
fn staged_rep(s: &crate::check::Staged) -> Sx {
    match &s.rep {
        Some(bytes) => Sx::call("%fx26-rep-of-hex", [Sx::Str(bytes.iter().map(|b| format!("{b:02x}")).collect())]),
        None => Sx::Bool(false),
    }
}

