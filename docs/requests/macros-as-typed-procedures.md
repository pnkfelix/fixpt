# Request to Fixpt: a macro as a typed procedure over scoped terms

Status: drafted 2026-12-17 for *The Effectful Fixer*
(`pnkfelix/effectful-fixer`), with the user, for the user to take to the
Fixpt team. Tried against Fixpt cb71905. Nothing in Fixpt was changed
or prototyped; what is called "the model" below is FX-26 programs that
run today, kept in the book's repository under `notes/macros-model/`,
with the log of how they were arrived at in `notes/friction-macros.md`.

## Why

The user, of FX-26's macros: "the current macro API in FX26 still feels
clunky to me. I don't know what bothers me about it." A book chapter on
macros was begun as an investigation to find out, and is tabled until
this is answered.

What the investigation found is a seam. FX-26 has two systems for
saying what a thing is. For values: types, effects, regions, sizes,
kinds, one checker. For syntax: `expr`, `bvar`, `bind`, `export`,
`many`, `letrec-shape`, `union`, with its own recursion, its own unions,
its own binding and its own usage count. What was found sits on the
seam:

- A signature is checked against a `syntax-rules` definition once,
  which is the good part. But a procedural macro is `datum` to `datum`,
  and its contract is tested at each use by running the transformer
  twice: a transformer that breaks its contract is found by the first
  use that happens to show it.
- A signature cannot be asked for or printed; `define-syntax` is the one
  definition that says nothing back.
- An `expr` has no type, so a type error in a use is reported inside
  the template ("the branches are a bool and a int / in the expansion
  of `my-or`").
- An operand the template drops is never checked: `(first-of 1 (+ 'a
  1))` is `1`.

## What is asked, in layers

This is not a request that every macro be written against typed terms.
That would cost real expressiveness (below). It is a request for a
second way to write a transformer, between the two there are.

### Layer 1, unchanged: `datum` transformers

`er-macro-transformer` and the rest stay as they are, for whatever the
layers below cannot say.

### Layer 2, the main request: a transformer over scoped terms

A transformer that is an ordinary FX-26 procedure whose parameters and
result are *terms indexed by the type of their free variables*, so that
its type is its signature and the ordinary checker proves its scoping,
once, at the definition.

The model, today:

```
(define-generative (more (v type))
  (sumof (#:here unit) (#:there v)) #:seal in #:unseal out)
(define-generative (term (v type))
  (sumof (#:var v) (#:lit int)
         (#:lam (term (more v)))
         (#:app (tupleof (term v) (term v))))
  #:seal fold #:unseal unfold)
(define-type none (sumof))

(define* let1
  (poly ((v type)) (subr pure ((term v) (term (more v))) (term v)))
  (plambda ((v type))
    (lambda (init body)
      (fold (sum #:app (tuple (fold (sum #:lam body)) init))))))
```

- `(bind x in body)` is `body : (term (more v))`.
- The wrong template (`init` under the binder, `body` outside) is
  refused where `let1` is defined: "a (term (more v)) is expected here,
  and this is a (term v)".
- `poly ((v type))` is the hygiene: the body is checked for every `v`,
  so it can name no variable it was not handed. An operand put under a
  binder of the template's own must be `weaken`ed, or it does not
  check.
- A closed term is a `(term none)`; an unbound variable is "a none is
  expected here".
- `let*` (a telescope, `(tele v w)`: clauses from scope `v` to scope
  `w`) and a parallel `let` of any number of clauses (`(rib o v w)`)
  are written the same way, and their misuses refused. So `(x ...)`,
  `export` and `export*` have types.
- Every procedure in the model is `pure` and shown to end. Expansion
  of such a macro needs no limit.

What Fixpt would have to add is **the bridge**, since none of the above
touches `define-syntax`:

1. **A term type the expander knows**: FX-26's core syntax, not the toy
   above, indexed by scope. Standard, or declared by the user and
   registered; the team's choice. It must cover the binders of
   descriptions too (type, region and effect variables), which the
   model does not, and where we are least sure.
2. **A use read by the transformer's type.** At `(m operand …)` the
   expander reads each operand as the parameter's type says (a term in
   the use's scope; a term under one binder, the binder's name taken
   from the use; a clause list), calls the procedure, and turns the
   result back into core syntax.
3. **Quotation.** A template written as syntax, elaborated to the
   constructors and checked as they are. Nobody should write `(fold
   (sum #:app (tuple …)))`.
4. **A place for `(macro SHAPE …)`.** Either a written signature
   elaborates to such a type (then a `syntax-rules` macro can print
   its type, like every other definition), or the two stand side by
   side. We do not know which is right.

Expressiveness: as far as we can tell this excludes what a signature
already excludes (a template that makes names, or captures on purpose)
and nothing more; expansions are still type-checked afterwards, as now.
That claim is the one most worth the team's doubt.

An operand need not be code. A macro with a clause grammar of its own
takes an ordinary datatype; a shape is then a type.

### Layer 3, optional and later: terms that know their type

For macros that are functions on expressions (`my-or`, `let1`,
`while`), a term indexed by its own type as well, so that a misuse is
reported at the use, about the operand:

```
(my-or (yes #f) (lit 5))
;; a (code none bool) is expected here, and this is a (code none int)
```

The model has `(code v t)` as a `(term v)` made new, with typed
constructors, and `lam` handing its body-builder the bound variable at
its type. It is sound by abstraction only.

This layer limits what can be written, and must stay a choice. Not
expressible in it: a macro whose result type depends on the shape of
its operands (a record from a field list); fragments that are not
expressions (a clause, a pattern); and, sharpest for FX-26, a template
that binds in the language of the index, as one that wraps `letregion`
returns code whose type names a region the template bound.

## What would make both layers honest: GADT refinement

`docs/research/gadts.md` proposes constructors with their own result
types, and refinement in `tagcase`; it is not built. The model has two
places that are sound only by convention for want of it:

- a telescope's end cannot say "here `w` is `v`", so it holds a
  coercion `(subr pure ((term w)) (term v))` that the constructor fills
  with the identity;
- `(code v t)` trusts its constructors, and a procedure that takes one
  apart learns nothing of `t`.

Layer 2 can ship without it (seal the constructors in a module). Layer
3 for macros that inspect their operands cannot.

## A separate, small report

A regular generative tree whose node is `(pairof tree tree acyclic)`,
walked by `(go (car p))` and `(go (cdr p))` of the `tagcase` arm's value
`p`, is refused as `pure` ("nothing smaller, or related, is passed by
the call of `go` in `go`"); with `tupleof` or `productof` it is
accepted. `docs/fx26.md` lists the `car` and `cdr` of an `acyclic` pair
among the parts size-change follows. `docs/research/examples/gadts/
nest-polyrec.fx` declares `spin` on a walk that may not need it.

## Named, not asked

An effect index beside the type. `letrec`, and macros that make
definitions. Macros that compare names (`else`, trailmarks). Binder
names kept for messages. Whether "placed once" (`many`), which
signatures already check, belongs in these types: it is a linear
discipline on syntax, and the user has an eye on lollipop arrows for
2027.

## Programs to aim at

Each runs today as the model and would become a real macro:

1. `let1`, and its wrong template refused at the definition.
2. `my-let*` and `my-let` over any number of clauses; a clause that
   names a later binder refused.
3. A transformer with a contract it breaks, refused when defined, not
   at the first use that shows it.
4. (Layer 3) `my-or` given a number, refused at the use in the user's
   terms.
5. (Layer 3; not yet run in the model) `(first-of 1 (+ 'a 1))` refused.
