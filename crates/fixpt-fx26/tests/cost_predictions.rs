//! Cost predictions' lint (`docs/research/cost-predictions.md` §3; `TODO.md`
//! §366, step 3): the sites of each program here, golden, in
//! `tests/programs/predict/lint/`: `NAME.sites.txt` every site, predicted
//! or not, what the lint lists of the program with its predictions left
//! out; `NAME.missing.txt` those with none, what `--cost-predictions lint`
//! lists. `FIXPT_BLESS=1` rewrites them.

use fixpt_read::FileId;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

/// The programs, from the repository's root: the five corpus programs of
/// the note's §6, annotated (nothing missing), and the tests of this one.
const PROGRAMS: &[&str] = &[
    "scheme-bench/primes.fx",
    "scheme-bench/nqueens.fx",
    "scheme-bench/deriv.fx",
    "scheme-bench/string.fx",
    "crates/fixpt-fx26/tests/programs/bench/lists.fx",
    "crates/fixpt-fx26/tests/programs/predict/dedup.fx",
    "crates/fixpt-fx26/tests/programs/predict/lint-cases.fx",
];

/// `errors`, each a line as the command line writes it, from `path`.
fn lines(path: &str, text: &str, errors: &[fixpt_fx26::FxError]) -> String {
    errors
        .iter()
        .map(|e| {
            let (line, col) = fixpt_fx26::chars::line_col(text, e.span.start as usize);
            format!("{path}:{line}:{col}: {}\n", e.message)
        })
        .collect()
}

fn golden(name: &str, kind: &str, want: &str) -> Option<String> {
    let file = format!("{ROOT}/crates/fixpt-fx26/tests/programs/predict/lint/{name}.{kind}.txt");
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(&file, want).expect("writes the golden");
    }
    let have = std::fs::read_to_string(&file).unwrap_or_default();
    (have != want).then(|| format!("{file} differs; it would be:\n{want}"))
}

#[test]
fn each_programs_sites_are_as_golden() {
    let mut wrong = Vec::new();
    for path in PROGRAMS {
        let text = std::fs::read_to_string(format!("{ROOT}/{path}")).expect("reads the program");
        let name = path.rsplit('/').next().unwrap().trim_end_matches(".fx");
        let mut c = fixpt_fx26::Checker::new();
        let sites = c.cost_prediction_sites(FileId(0), &text).unwrap_or_else(|e| panic!("{path}: {}", e.message));
        let missing = c.missing_cost_predictions(FileId(0), &text).unwrap_or_else(|e| panic!("{path}: {}", e.message));
        wrong.extend(golden(name, "sites", &lines(path, &text, &sites)));
        wrong.extend(golden(name, "missing", &lines(path, &text, &missing)));
    }
    assert!(wrong.is_empty(), "{}\nrun `FIXPT_BLESS=1 cargo test -p fixpt-fx26 --test cost_predictions`", wrong.join("\n"));
}

/// Two members of one loop, predicted apart, are refused.
#[test]
fn one_loop_two_predictions() {
    let text = std::fs::read_to_string(format!("{ROOT}/crates/fixpt-fx26/tests/programs/predict/two-predictions.fx")).unwrap();
    let mut c = fixpt_fx26::Checker::new();
    let e = c.missing_cost_predictions(FileId(0), &text).expect_err("refused");
    assert!(e.message.starts_with("one loop, two predictions"), "{}", e.message);
}

/// `text` with its predictions deleted: each `#:of-size NAME` and
/// `#:at-most E`, `E` an atom or a list.
fn without_predictions(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = ["#:of-size", "#:at-most"].iter().filter_map(|k| rest.find(k)).min() {
        out.push_str(rest[..at].trim_end());
        let after = rest[at..].split_once(char::is_whitespace).map(|(_, r)| r.trim_start()).unwrap_or("");
        let end = if after.starts_with('(') {
            let mut depth = 0;
            after.char_indices().find(|&(_, c)| {
                depth += match c { '(' => 1, ')' => -1, _ => 0 };
                depth == 0
            }).map(|(i, _)| i + 1).expect("a balanced bound")
        } else {
            after.find(|c: char| c.is_whitespace() || c == ')').unwrap_or(after.len())
        };
        rest = &after[end..];
    }
    out.push_str(rest);
    out
}

/// Check mode off, predictions are free: each program lowers to the same
/// Scheme as with its predictions deleted (`TODO.md` §366, step 3).
#[test]
fn predictions_lower_to_nothing() {
    for name in ["dedup", "check-cases", "lint-cases"] {
        let text = std::fs::read_to_string(format!("{ROOT}/crates/fixpt-fx26/tests/programs/predict/{name}.fx")).unwrap();
        let bare = without_predictions(&text);
        assert!(!bare.contains("#:at-most") && bare.len() < text.len(), "{name}");
        let with = fixpt_fx26::session::compile_program(&text).unwrap_or_else(|e| panic!("{name}: {}", e.message));
        let without = fixpt_fx26::session::compile_program(&bare).unwrap_or_else(|e| panic!("{name}, bare: {}", e.message));
        assert_eq!(with.code, without.code, "{name}");
    }
}
