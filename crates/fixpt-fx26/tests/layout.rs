//! The object layout's FX-26 copy, `src/layout.fx`, is generated from the one
//! table in `fixpt_heap::layout`, and must be exactly what the generator
//! produces. `FIXPT_BLESS=1` rewrites it.

const PATH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/src/layout.fx");

#[test]
fn layout_fx_is_generated_from_the_table() {
    let want = fixpt_heap::layout::fx26_module();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(PATH, &want).expect("writes layout.fx");
    }
    let have = std::fs::read_to_string(PATH).unwrap_or_default();
    assert!(
        have == want,
        "src/layout.fx is not what fixpt_heap::layout generates; \
         run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`"
    );
}

/// And it is FX-26 that checks.
#[test]
fn layout_fx_checks() {
    let mut c = fixpt_fx26::Checker::new();
    let text = format!("{} tag-bloblet", fixpt_fx26::LAYOUT);
    let k = c.check_program(&text).unwrap_or_else(|e| panic!("layout.fx does not check: {e}"));
    assert_eq!(c.show_ty(k.ty), "int");
}

/// Likewise the compiler's table of standard operations, `src/standard.fx`,
/// generated from the lowering's.
#[test]
fn standard_fx_is_generated_from_the_lowering() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/standard.fx");
    let want = fixpt_fx26::lower::standard_fx26_module();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(path, &want).expect("writes standard.fx");
    }
    let have = std::fs::read_to_string(path).unwrap_or_default();
    assert!(have == want, "src/standard.fx is not what the lowering's table generates; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}

/// And what the compiler written in FX-26 knows of the hand-encoded machine,
/// `src/native-layout.fx`, generated from it.
#[test]
fn native_layout_fx_is_generated_from_the_machine() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/native-layout.fx");
    let want = fixpt_native::cellular::fx26_module();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(path, &want).expect("writes native-layout.fx");
    }
    let have = std::fs::read_to_string(path).unwrap_or_default();
    assert!(have == want, "src/native-layout.fx is not what the machine generates; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}

/// The same of the x86_64 machine, `src/native-x64-layout.fx`, for
/// `native-x64.fx`.
#[test]
fn native_x64_layout_fx_is_generated_from_the_machine() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/native-x64-layout.fx");
    let want = fixpt_native::cellular::x64::fx26_module();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(path, &want).expect("writes native-x64-layout.fx");
    }
    let have = std::fs::read_to_string(path).unwrap_or_default();
    assert!(have == want, "src/native-x64-layout.fx is not what the machine generates; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}

/// And what its register code's compiler, `native-x64-regs.fx`, knows
/// beyond that: `src/native-x64-regs-layout.fx`.
#[test]
fn native_x64_regs_layout_fx_is_generated_from_the_machine() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/native-x64-regs-layout.fx");
    let want = fixpt_native::cellular::x64::fx26_regs_module();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(path, &want).expect("writes native-x64-regs-layout.fx");
    }
    let have = std::fs::read_to_string(path).unwrap_or_default();
    assert!(have == want, "src/native-x64-regs-layout.fx is not what the machine generates; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}

/// The same of arm64's register code, `src/native-arm64-regs-layout.fx`,
/// for `native-arm64-regs.fx`.
#[test]
fn native_arm64_regs_layout_fx_is_generated_from_the_machine() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/native-arm64-regs-layout.fx");
    let want = fixpt_native::cellular::fx26_regs_module();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(path, &want).expect("writes native-arm64-regs-layout.fx");
    }
    let have = std::fs::read_to_string(path).unwrap_or_default();
    assert!(have == want, "src/native-arm64-regs-layout.fx is not what the machine generates; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}

/// And what the native convention's compiler written in FX-26,
/// `native-direct-x64.fx`, knows of that convention on x86_64:
/// `src/native-direct-x64-layout.fx`.
#[test]
fn native_direct_x64_layout_fx_is_generated_from_the_machine() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/native-direct-x64-layout.fx");
    let want = fixpt_native::direct::fx26_direct_module();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(path, &want).expect("writes native-direct-x64-layout.fx");
    }
    let have = std::fs::read_to_string(path).unwrap_or_default();
    assert!(have == want, "src/native-direct-x64-layout.fx is not what the machine generates; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}

/// And that module's signature: `src/native-direct-x64-layout-types.fx`.
#[test]
fn native_direct_x64_layout_types_fx_is_generated_from_the_machine() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/native-direct-x64-layout-types.fx");
    let want = fixpt_native::direct::fx26_direct_module_sig();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(path, &want).expect("writes native-direct-x64-layout-types.fx");
    }
    let have = std::fs::read_to_string(path).unwrap_or_default();
    assert!(have == want, "src/native-direct-x64-layout-types.fx is not what the machine generates; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}

/// And what the native convention's compiler to arm64 written in FX-26,
/// `native-direct-arm64.fx`, knows of that convention on arm64:
/// `src/native-direct-arm64-layout.fx`.
#[test]
fn native_direct_arm64_layout_fx_is_generated_from_the_machine() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/native-direct-arm64-layout.fx");
    let want = fixpt_native::direct::fx26_direct_arm64_module();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(path, &want).expect("writes native-direct-arm64-layout.fx");
    }
    let have = std::fs::read_to_string(path).unwrap_or_default();
    assert!(have == want, "src/native-direct-arm64-layout.fx is not what the machine generates; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}

/// And that module's signature: `src/native-direct-arm64-layout-types.fx`.
#[test]
fn native_direct_arm64_layout_types_fx_is_generated_from_the_machine() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/native-direct-arm64-layout-types.fx");
    let want = fixpt_native::direct::fx26_direct_arm64_module_sig();
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(path, &want).expect("writes native-direct-arm64-layout-types.fx");
    }
    let have = std::fs::read_to_string(path).unwrap_or_default();
    assert!(have == want, "src/native-direct-arm64-layout-types.fx is not what the machine generates; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}

/// FX-26's standard core of a native convention, `src/convention-standard.fx`
/// (`docs/fx26.md`, "A convention's core"): for each target, the clauses of
/// the roles the language fixes, as fixpt's tables make them (`fixpt_runtime`'s
/// `native-*.conv`), against which `fx26:convention.fx`'s `cv-standard-core`
/// holds an implementation. `FIXPT_BLESS=1` rewrites it.
#[test]
fn convention_standard_fx_is_generated_from_the_tables() {
    const PATH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/src/convention-standard.fx");
    const CORE: [&str; 6] = ["target", "values", "closures", "code", "frames", "fuel"];
    // Its head: what it is, and its one definition begun.
    let mut want = String::from(include_str!("convention-standard-head.fx"));
    for text in [fixpt_runtime::NATIVE_CONVENTION_ARM64, fixpt_runtime::NATIVE_CONVENTION_X86_64] {
        want.push_str("\n   (list");
        for clause in text.lines().filter(|l| CORE.iter().any(|r| l.strip_prefix('(').is_some_and(|l| l.starts_with(&format!("{r} ")) || l.starts_with(&format!("{r})"))))) {
            assert!(!clause.contains('"') && !clause.contains('\\'), "{clause}");
            let pieces: Vec<String> = clause.as_bytes().chunks(80).map(|c| format!("\"{}\"", String::from_utf8_lossy(c))).collect();
            if pieces.len() == 1 {
                want.push_str(&format!("\n    {}", pieces[0]));
            } else {
                want.push_str("\n    (string-append");
                for p in pieces {
                    want.push_str(&format!("\n     {p}"));
                }
                want.push(')');
            }
        }
        want.push(')');
    }
    want.push_str("))\n");
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(PATH, &want).expect("writes convention-standard.fx");
    }
    let have = std::fs::read_to_string(PATH).unwrap_or_default();
    assert!(have == want, "src/convention-standard.fx is not what the tables make; run `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test layout`");
}
