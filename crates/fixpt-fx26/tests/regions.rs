//! `letrena` and `letreap` (PLAN.md, "Regions that end"): a region that
//! lives while its body runs, as an arena or as a heap of its own. The two
//! share their typing rule, which both checkers apply (`tests/checker.rs`
//! reads these programs and compares them). Register code makes a
//! `letrena`'s allocations in a region of the heap's where it can
//! (`tests/register_code.rs`); otherwise, and in every other back end, a
//! region's allocation is the heap's, and the body just runs.

use fixpt_fx26::Checker;
use fixpt_read::FileId;

fn check(program: &str) -> Result<Vec<String>, String> {
    let mut c = Checker::new();
    let forms = c.read_in(FileId(0), program).map_err(|e| e.message)?;
    let done = c.declare_ahead(&forms).map_err(|e| e.message)?;
    let mut out = Vec::new();
    for (f, done) in forms.iter().zip(done) {
        if !done {
            if let fixpt_fx26::Top::Exp(k) = c.top(f).map_err(|e| e.message)? {
                out.push(format!("{} ! {}", c.show_ty(k.ty), c.show_effect(&k.effect)));
            }
        }
    }
    Ok(out)
}

/// A body that allocates in its region, and gives back only what does not
/// mention it: pure, since nothing outside can see the region.
#[test]
fn what_happens_in_a_region_is_masked() {
    assert_eq!(
        check("(letrena r (let ((xs (the (listof int r) (cons 1 (cons 2 nil))))) (+ (car xs) (car (cdr xs)))))"),
        Ok(vec!["int ! pure".to_string()])
    );
    assert_eq!(
        check("(define add-to (subr pure (int) int) (lambda (n) (letreap r (let ((b (the (ref int r) (new 0)))) (begin (set b (+ (get b) n)) (get b)))))) (add-to 41)"),
        Ok(vec!["int ! (read (globals add-to))".to_string()])
    );
}

/// What would carry the region out is rejected.
#[test]
fn a_region_cannot_escape_in_the_value() {
    assert_eq!(
        check("(letrena r (the (listof int r) (cons 1 nil)))"),
        Err("the value of `letrena r` would outlive its region: its type is (listof int r)".to_string())
    );
    let e = check("(letreap r (let ((b (the (ref int r) (new 0)))) (lambda () (get b))))");
    assert!(e.as_ref().is_err_and(|m| m.contains("would outlive its region")), "{e:?}");
}

/// A continuation captured inside, up to a prompt outside, could be resumed
/// after the region is gone: rejected.
#[test]
fn no_continuation_may_outlive_a_region() {
    let e = check(include_str!("programs/regions/continuation-escapes.fx"));
    assert!(e.as_ref().is_err_and(|m| m.contains("a continuation captured in `letreap r`")), "{e:?}");
}

#[test]
fn a_region_is_named_without_at() {
    assert_eq!(check("(letrena @r 1)"), Err("a `letrena` binds a region variable's name, without `@`".to_string()));
    assert_eq!(check("(letreap @r 1)"), Err("a `letreap` binds a region variable's name, without `@`".to_string()));
}

/// A region's name is also a value, `(place r)`, which `rcons` allocates
/// in; like anything that mentions the region, it cannot leave the body,
/// and a closure over it is as bound to the region as the region is.
#[test]
fn a_region_is_a_value_to_allocate_in() {
    assert_eq!(check("(letrena r (car (the (listof int r) (rcons r 1 nil))))"), Ok(vec!["int ! pure".to_string()]));
    assert_eq!(check("(letreap r (car (cdr (the (listof int r) (rcons r 1 (rcons r 2 nil))))))"), Ok(vec!["int ! pure".to_string()]));
    assert_eq!(
        check("(letrena r r)"),
        Err("the value of `letrena r` would outlive its region: its type is (place r)".to_string())
    );
    let e = check("(letrena r (lambda ((x int)) (the (listof int r) (rcons r x nil))))");
    assert!(e.as_ref().is_err_and(|m| m.contains("would outlive its region")), "{e:?}");
    assert_eq!(
        check("(define f (subr pure (int) int) (lambda (n) (letrena r (let ((k (lambda ((x int)) (the (listof int r) (rcons r x nil))))) (car (k n)))))) (f 3)"),
        Ok(vec!["int ! (read (globals f))".to_string()])
    );
}

/// Each allocator has a version that takes the region to allocate in, whose
/// result is in that region.
#[test]
fn every_allocator_takes_a_region() {
    assert_eq!(check("(letrena r (get (rnew r 1)))"), Ok(vec!["int ! pure".to_string()]));
    assert_eq!(check("(letrena r (array-length (the (arrayof int r) (rmake-array r 3 0))))"), Ok(vec!["(nat 3) ! pure".to_string()]));
    assert_eq!(check("(letrena r (bloblet-ref (rmake-bloblet r 0 7) 0))"), Ok(vec!["int ! pure".to_string()]));
    assert_eq!(
        check("(letrena r (rmake-bloblet r 0 7))"),
        Err("the value of `letrena r` would outlive its region: its type is (bloblet (fields int) r)".to_string())
    );
    assert_eq!(check("(rmake-bloblet 1 0 7)"), Err("a region is expected here, and this is a int".to_string()));
}

/// A closure made in a region reads the region when called, so its type
/// mentions the region, and it cannot leave; a `plambda` may make one,
/// its only effect allocating, though nothing else that allocates.
#[test]
fn closures_in_a_region() {
    assert_eq!(check("(letrena r ((rlambda r ((x int)) (+ x 1)) 2))"), Ok(vec!["int ! pure".to_string()]));
    assert_eq!(
        check("(letrena r (rlambda r ((x int)) x))"),
        Err("the value of `letrena r` would outlive its region: its type is (subr (read r) (int) int)".to_string())
    );
    let e = check("(letrena r (let ((f (the (subr pure (int) int) (rlambda r ((x int)) x)))) (f 1)))");
    assert!(e.is_err(), "a closure in r is not pure to call: {e:?}");
    assert_eq!(
        check("(letrena r ((proj (plambda ((t type)) (rlambda r ((x t)) x)) int) 3))"),
        Ok(vec!["int ! pure".to_string()])
    );
    let e = check("(letrena r (get (proj (plambda ((t type)) (rnew r 1)) int)))");
    assert!(e.as_ref().is_err_and(|m| m.contains("a `plambda` body must be pure")), "{e:?}");
}

/// `letregion` binds a region for analysis only: its body is masked as a
/// `letrena`'s is, nothing mentioning it may leave, and its name is no
/// value, since it makes no place.
#[test]
fn a_letregion_is_a_region_with_no_place() {
    assert_eq!(check("(letregion r (car (the (listof int r) (cons 1 nil))))"), Ok(vec!["int ! pure".to_string()]));
    assert!(check("(letregion r (the (listof int r) (cons 1 nil)))").unwrap_err().contains("would outlive its region"));
    assert!(check("(letregion r (car (the (listof int r) (rcons r 1 nil))))").unwrap_err().contains("unbound variable `r`"));
    assert_eq!(check("(letrena r r)"), Err("the value of `letrena r` would outlive its region: its type is (place r)".to_string()));
}

/// `letfreeze` binds a region for analysis, as `letregion` does, and its
/// value leaves with that region made `const`: frozen data, which reading is
/// pure and nothing may write. What leaves may not keep a way to write it.
#[test]
fn a_letfreeze_freezes_its_regions_data() {
    let build = "(letfreeze r (let ((xs (the (listof int r) (cons 1 nil)))) (begin (set-car! xs 2) xs)))";
    assert_eq!(check(build), Ok(vec!["(listof int const) ! pure".to_string()]));
    assert_eq!(check(&format!("(car {build})")), Ok(vec!["int ! pure".to_string()]));
    assert_eq!(check(&format!("(set-car! {build} 3)")), Err("this writes frozen data, whose region is `const`".to_string()));
    assert!(check("(letfreeze r (let ((xs (the (listof int r) (cons 1 nil)))) (lambda () (set-car! xs 2))))")
        .unwrap_err()
        .contains("could still write its region's data"));
}

/// Identity (PLAN.md Q5):  is pure and takes any two values of a
/// type, frozen data too, where  means only that they are equal. A mapping
/// keyed by frozen data compares it by structure, never by identity, so its
/// lookups never depend on what was shared, and only read (`TODO.md` §324).
#[test]
fn eq_and_a_mapping_take_frozen_data() {
    let build = "(letfreeze r (the (pairof int (listof int r) r) (cons 1 nil)))";
    assert_eq!(check(&format!("(let ((xs {build})) (eq? xs xs))")), Ok(vec!["bool ! pure".to_string()]));
    assert_eq!(check("(let ((p (the (pairof int int @h) (cons 1 2)))) (eq? p p))"), Ok(vec!["bool ! pure".to_string()]));
    let key = "(pairof int (listof int const) const)";
    let t = format!("(the (mapping {key} int @t) (make-mapping (identity-of {key})))");
    let got = check(&format!("(mapping-has? {t} {build})"));
    assert!(got.as_ref().is_ok_and(|v| v.iter().all(|l| !l.contains("write"))), "{got:?}");
}

/// F13 (`docs/research/soundness-findings.md`): a `data` binder is data at a
/// place, `(t data p)`, or in the heap, `(t data)`; `acyclic?` and
/// `length-is?` read the place. A closure walking arena data cannot leave
/// the arena (`programs/regions/acyclic-walk-escapes.fx`), heap data stays
/// `pure`, and place data needs a binder with its place.
#[test]
fn data_is_at_a_place() {
    let escapes = include_str!("programs/regions/acyclic-walk-escapes.fx");
    assert_eq!(check(escapes).unwrap_err(), "the value of `letrena p` would outlive its region: its type is (subr (read (const p)) () bool)");
    assert_eq!(check("(acyclic? (the (listof int acyclic) nil))"), Ok(vec!["bool ! pure".to_string()]));
    let same = "(define same (poly ((t data)) (subr pure (t) t)) (lambda (x) x))";
    let placed = "(letrena a (car (same (letfreeze (r a) (the (listof int r) (rcons a 1 nil))))))";
    assert_eq!(check(&format!("{same} {placed}")).unwrap_err(), "`t` is bound as data at heap, and a (listof int (acyclic a)) is data in another place");
    let same_at = "(define same (poly ((p place) (t data p)) (subr pure (t) t)) (lambda (x) x))";
    assert_eq!(check(&format!("{same_at} {placed}")), Ok(vec!["int ! (read (globals same))".to_string()]));
}

/// A `distinct` region binder (`docs/research/region-anti-aliasing.md`,
/// variant (C), a prototype): given two regions it checks; given one region
/// twice, or a region its procedure's type mentions, refused; inside, the
/// binder is distinct from the others, which may still be one region; and
/// a procedure needing one is no procedure that does not.
#[test]
fn distinct_region_binders() {
    let ok = check(include_str!("programs/regions/distinct-swap.fx")).expect("checks");
    assert_eq!(ok.last().map(String::as_str), Some("int ! (read (globals swap))"));
    for (p, want) in [
        (include_str!("programs/regions/distinct-one-region.fx"), "`r1` is distinct, and is given r, as `r2` is"),
        (include_str!("programs/regions/distinct-mentioned.fx"), "`r` is distinct, and @heap may be a region the procedure's type mentions"),
        (include_str!("programs/regions/distinct-passes-on.fx"), "`r1` is distinct, and r2 may be r3, given for `r2`"),
        (include_str!("programs/regions/distinct-not-loose.fx"), "`r1` is distinct, and r1 may be r2, given for `r2`"),
    ] {
        let err = check(p).expect_err("refused");
        assert!(err.contains(want), "{err}");
    }
}

/// Frozen data is covariant in the order of lifetimes (Kayak's,
/// 2026-10-28; `Checker::frozen_le`): accepted where it lives longer than
/// expected, the heap than a place, an outer place than an inner one;
/// refused where it is writable, leaves its place, or lives shorter.
#[test]
fn frozen_data_is_covariant_in_lifetimes() {
    assert!(check(include_str!("programs/regions/frozen-covariant.fx")).is_ok());
    assert!(check(include_str!("programs/terminate/frozen-place-walk.fx")).is_ok());
    for (program, says) in [
        (include_str!("programs/regions/frozen-covariant-writable.fx"), "a (listof int r) is expected here, and this is a (listof int acyclic)"),
        (include_str!("programs/regions/frozen-covariant-escapes.fx"), "would outlive its region"),
        (include_str!("programs/regions/frozen-covariant-write.fx"), "this writes frozen data"),
        (include_str!("programs/regions/frozen-covariant-backwards.fx"), "a (listof int acyclic) is expected here, and this is a (listof int (acyclic p))"),
        (include_str!("programs/regions/frozen-covariant-inner.fx"), "a (listof int (acyclic p)) is expected here, and this is a (listof int (acyclic q))"),
    ] {
        let e = check(program).expect_err("refused");
        assert!(e.contains(says), "{says}: {e}");
    }
}

/// What a place that can be written holds is the type expected, not one
/// within it, and a refusal for that alone says so, and where (`TODO.md`
/// §361; `Checker::loosened`, `k-loosened`): a list at such a region where
/// a union of `nil` and its pairs is, a reference's, a pair's head, an
/// array's; not a refusal that covariance would not lift.
#[test]
fn a_written_places_invariance_is_said() {
    let why = "can be written, so what it holds must be the type expected, not one within it";
    for (program, says) in [
        (
            include_str!("programs/regions/written-list-union.fx"),
            "a pair at @t can be written, so what it holds must be the type expected, not one within it: in its tail, a (listof v @t) where a v is expected (a frozen pair's need only fit)",
        ),
        (include_str!("programs/regions/written-ref.fx"), "a reference at @r can be written, so what it holds must be the type expected, not one within it: in its contents, a (nat 3) where a int is expected"),
        (include_str!("programs/regions/written-pair-head.fx"), "in its head, a (nat 1) where a int is expected (a frozen pair's"),
        (include_str!("programs/regions/written-array.fx"), "an array at @t can be written, so what it holds must be the type expected, not one within it: in its elements, a (nat 1) where a int is expected"),
    ] {
        let e = check(program).expect_err("refused");
        assert!(e.contains(says), "{says}: {e}");
    }
    let e = check(include_str!("programs/regions/written-not-why.fx")).expect_err("refused");
    assert!(e.contains("is expected here") && !e.contains(why), "{e}");
}

/// Masking keeps `read` and `write` on a region the result's type mentions
/// (Heist's report, 2026-10-29; `Checker::mask_keeps`): a procedure that
/// writes what it allocated in its region parameter and returns says so, and
/// so cannot be instantiated at `acyclic`, where the write would make a
/// cycle `acyclic` promises is not there. Saying so, it is used as before
/// at a region that is written.
#[test]
fn masking_keeps_writes_to_the_results_regions() {
    for (program, says) in [
        (include_str!("programs/regions/result-write-is-kept.fx"), "beyond what is expected, it has (write r)"),
        (include_str!("programs/regions/result-write-at-acyclic.fx"), "this writes frozen data"),
    ] {
        let e = check(program).expect_err("refused");
        assert!(e.contains(says), "{says}: {e}");
    }
    let said = "(define f (poly ((r region)) (subr (maxeff (alloc r) (write r)) (int) (listof int r)))
                  (plambda ((r region))
                    (lambda (x) (let ((l (the (listof int r) (cons x nil)))) (begin (set-cdr! l (cons 2 nil)) l)))))
                (car (f 1))";
    assert!(check(said).is_ok(), "{:?}", check(said));
}

/// A sum or product built by `placing-in` is at its place's frozen data,
/// `(acyclic r)`: it cannot be the value of the `letrena` that binds `r`,
/// and reading it is an effect on `r`, which a `pure` closure may not have
/// (`docs/fx26.md`, "Sums and products in a place").
#[test]
fn placed_data_stays_in_its_place() {
    assert_eq!(
        check(include_str!("programs/regions/data-escapes.fx")),
        Err("the value of `letrena r` would outlive its region: its type is (sumof (#:some int) #:at (acyclic r))".to_string())
    );
    let e = check(include_str!("programs/regions/data-read-effect.fx"));
    assert!(e.as_ref().is_err_and(|m| m.contains("beyond what is expected, it has (read (acyclic a))")), "{e:?}");
    assert_eq!(
        check(include_str!("programs/regions/data-other-region.fx")),
        Err("a (sumof (#:some int)) is expected here, and this is a (sumof (#:some int) #:at (acyclic r))".to_string())
    );
}

/// Data in the heap is where data in a place is expected, as frozen data
/// is: the heap outlives every place. A branch's sums, one in the heap and
/// one in the arena, join at the arena's; so do a `oneof`'s.
#[test]
fn heap_data_is_placed_data() {
    assert_eq!(check(include_str!("programs/regions/data-covariant.fx")), Ok(vec!["int ! (maxeff spin (read (globals f)))".to_string()]));
    assert_eq!(
        check(concat!(
            "(letrena r (let ((s (if (= 1 2) (placing-in r (sum #:a 1)) (sum #:b 2))))",
            " (tagcase s (#:a k k) (#:b k k))))"
        )),
        Ok(vec!["int ! pure".to_string()])
    );
    assert_eq!(
        check("(letrena r (the (oneof (sumof (#:a int) #:at (acyclic r)) (sumof (#:b int))) (sum #:b 1)))"),
        Err("the value of `letrena r` would outlive its region: its type is (sumof (#:a int) (#:b int) #:at (acyclic r))".to_string())
    );
}

/// `placing-in` takes a place and an expression; `#:at` comes last.
#[test]
fn placing_in_and_at_are_written_so() {
    assert_eq!(check(include_str!("programs/regions/data-not-a-place.fx")), Err("a place is expected here, and this is a int".to_string()));
    assert_eq!(check("(the (productof #:at acyclic (#:x int)) (product (#:x 1)))"), Err("`#:at region` last, after the parts".to_string()));
    assert_eq!(check("(placing-in)"), Err("`(placing-in place expression)`".to_string()));
}

/// `(place-of @c)`, a constant's place (Kayak's, 2026-12-08): only of a
/// constant; data built there is the heap's, so it may leave any body and
/// a global may keep it; a builder polymorphic in its place builds there,
/// its place inferred from the argument though its result says only the
/// heap's `acyclic`; and `letfreeze` into a constant freezes into the heap
/// (its data only built, so `acyclic`).
#[test]
fn a_constants_place_is_the_heaps() {
    let why = "`place-of` takes a region constant, `@name`; a place variable is its place's value already";
    assert_eq!(check(include_str!("programs/regions/place-of-variable.fx")), Err(why.to_string()));
    assert_eq!(check("(place-of @db)"), Ok(vec!["(place @db) ! pure".to_string()]));
    let left = "(letrena r (placing-in @db (sum #:a 1)))";
    assert_eq!(check(left), Ok(vec!["(sumof (#:a int)) ! pure".to_string()]));
    let typed = "(the (listof int acyclic) (rcons (place-of @db) 1 nil))";
    assert_eq!(check(typed), Ok(vec!["(listof int acyclic) ! pure".to_string()]));
    let frozen = "(letfreeze (r @db) (the (listof int r) (cons 1 nil)))";
    assert_eq!(check(frozen), Ok(vec!["(listof int acyclic) ! pure".to_string()]));
}

/// `placing-in` never copies: each value it gives is a sum, product or
/// `cons` it builds, through `if`, `let`, `begin`, `tagcase` and `the`; one
/// built before (a variable's), a procedure's, or a list `list` builds in
/// the heap, is refused where it is.
#[test]
fn placing_in_builds_what_it_gives() {
    let none = |_: &str| Err(PLACING_NONE.to_string());
    let refused = |name: &str| check(&std::fs::read_to_string(format!("{}/tests/programs/regions/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap());
    assert_eq!(refused("placing-in-made.fx"), none(""));
    assert_eq!(refused("placing-in-call.fx"), none(""));
    assert_eq!(refused("placing-in-branch.fx"), none(""));
    assert_eq!(refused("data-not-data.fx"), none(""));
}

/// A field's sum or product is built where its type says: in the place if
/// `#:at` it, in the heap if the heap's (`Datum::InHeap`).
#[test]
fn placed_fields_are_where_their_types_say() {
    assert_eq!(check(include_str!("programs/regions/placing-in-fields.fx")), Ok(vec!["int ! (maxeff spin (read (globals f)))".to_string()]));
}

/// A pair `placing-in` gives is built where its type says, as `rcons`'s
/// would be: nothing saying, at `(acyclic r)`, so it cannot leave the
/// `letrena`; told the heap's, in the heap, so it may.
#[test]
fn placed_pairs_are_where_their_types_say() {
    let left = "(letrena r (placing-in r (cons 1 nil)))";
    let why = "the value of `letrena r` would outlive its region: its type is (pairof int (listof int acyclic) (acyclic r))";
    assert_eq!(check(left), Err(why.to_string()));
    let told = "(letrena r (the (listof int) (placing-in r (cons 1 (cons 2 nil)))))";
    assert_eq!(check(told), Ok(vec!["(listof int acyclic) ! pure".to_string()]));
}

/// What `placing-in` says of a value it does not build.
const PLACING_NONE: &str = concat!(
    "`placing-in` makes in its place the sums, products and pairs it builds, and this value is not built here:",
    " build it here, or pass the place to what builds it"
);
