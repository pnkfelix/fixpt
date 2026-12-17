# μFX: one checker for values and macros, a Redex model

The user's question, 2026-12-17, of bridge item 4 of
`docs/requests/macros-as-typed-procedures.md`: the goal is a unified
system, where today's is two (types for values; `expr`, `bind`, `export`
and the rest for syntax, with a checker of their own). Can the proposed
type system be prototyped on its own? And: "I've been expecting the
evaluation of definitions to become an effect."

This model is that prototype. Nothing in Fixpt depends on it.

## Running it

```
raco test models/typed-macros/examples.rkt     # the request's programs, 20 checks
racket models/typed-macros/random.rkt 6000     # random templates against the claims
```

Racket 8.2 with Redex, as installed. `fx.rkt` is the language, the
judgment and the reduction relation; `expand.rkt` the expander.

## The calculus

**Definitions are an effect.** The judgment is `Γ ⊢ e : T ! E ⊣ X`: beside
a type and an effect (`pure` or `io`), a form gives the bindings `X` it
defines. `(seq e1 e2 …)` checks what follows `e1` with `X1` added: the
effect is indexed, taking the scope from `Γ` to `Γ+X1`. `(block e)`, a
`let`'s body and a `λ`'s body mask it, as a handler does. A `seq` is
associative (one in a `seq`'s place is spliced in).

**A macro is a procedure over code indexed by worlds**, after Pouillard and
Pottier, "A fresh look at programming with names and binders" (ICFP 2010):

| type | meaning |
|---|---|
| `(code W)` | an expression whose free names are world `W`'s |
| `(binder W1 W2)` | a name that, bound, takes code from `W1` to `W2` |
| `(form W1 W2)` | code that, run in `W1`, leaves `W2`: definitions as an effect, one level up |
| `(all (w world) T)` | hygiene: the template is checked for every world, so names none it was not given |

- A world is abstract. `W1 ⊆ W2` holds by a chain of binders in `Γ`, and
  is the only weakening. It is subtyping, and free: names at run time are
  never shifted, as de Bruijn indices would be.
- `(fresh (w b) W e)` makes a world and its binder, as `letregion` makes a
  region, and `w` may not escape `e`'s type.
- `(c-let b init body)`: `init` in `b`'s first world, `body` in its second.
  `(c-define b e)` is a `(form W1 W2)`; `(c-seq f1 f2)` meets `f1`'s end
  to `f2`'s start; `(c-block f)` masks.

The one judgment, `types`, checks a transformer at its definition and the
program its uses expand to.

**The expander** (`expand.rkt`) reads a use by its transformer's type,
`(all (w0 world) … (-> (P …) pure R))`:
- a `(binder W1 W2)` parameter takes an identifier, renamed fresh;
- a `(code W)` parameter takes an expression of `W`'s names, expanded
  first;
- `R = (code w0)` is an expression. `R = (form w0 Wn)` defines what `Wn`
  has past `w0`, and the enclosing `seq` (the handler) gives those names to
  the forms after the use.

Every binder of the program is renamed apart, and a transformer's own are
made fresh as it runs, so no two binders share a name.

A `(define-syntax m T e)` checks `e` against signature `T`. A signature is
a type, and `define-syntax` without one prints the type it found.

## Claims, and what was tested

1. **Scoping.** An accepted template expands every use to a term whose free
   names are the use's own.
2. **Exports are honest.** A `(form w0 Wn)` defines exactly what `Wn` says,
   so the forms after a use see those names.

`random.rkt` draws templates: half from Redex's generator, half from one
biased toward chains of definitions. It checks each at two signatures, an
expression's and a definition form's. In 6000 draws (seed 26):

| signature | distinct | accepted | accepted, ill-scoped | refused | refused, well-scoped unchecked |
|---|---|---|---|---|---|
| expression | 2947 | 198 | **0** | 2749 | 324 |
| forms | 3335 | 15 | **0** | 3320 | 34 |

Without the checker, every draw is run as written.

The examples (`examples.rkt`) are the request's targets 1–3:
- `let1`, and its wrong template refused at the definition;
- `my-or`, whose binder is made fresh and not captured by a use's `t`;
- `define-two` and `define-chain`, macros that define. Wrong orders and
  self-reference are refused.
- A broken contract is refused when defined.
- A transformer that is not pure, or not the type it says, is refused.

## Findings

- **Weakening is free.** With worlds in place of nested de Bruijn types,
  placing code under more binders is inclusion of worlds. The quadratic
  cost of shifting (gap 9 of the answer of 2026-12-17) goes away. The
  price is that names at run time must be distinct, which the expander
  provides by renaming apart.
- **Definitions as an effect fit at both levels.** At the value level, `X`
  and the `seq` rule. At the code level, `(form W1 W2)`. A defining
  macro's signature says what it defines, as a world. No existential
  scope is needed.
- **The signature orders definitions.** A chain `s → s1 → s2` is a
  telescope (`let*`, `define*`). Templates that define the same names in
  another order were refused even when well-scoped (most of the 34). A
  parallel rib needs a signature of its own. The request's `(rib o v w)`
  is the next thing to model.
- **One binder bound twice on a path is accepted.** For example,
  `(c-let x i (c-let x 0 b))`: with names, `b` sees the inner binding,
  while de Bruijn weakening would read it as the outer. That is not a
  scoping fault, but the two readings differ, so the rule must be chosen.
  Forbidding it makes binders linear in binding position. That is where
  the request's `many` (placed once) and the 2027 lollipop arrows meet
  this design. (`rebind` in `examples.rkt` pins today's reading.)
- **Most refused-but-well-scoped templates are honest refusals.** They
  include:
  - a form where an expression was wanted, which is what the signature
    said;
  - code of incomparable worlds joined;
  - a name defined twice;
  - a world variable reused in a nested `fresh`, a limit of the model only
    (it renames nothing in the checker).

## Not yet modelled (the gaps, in order)

1. Ribs: any number of clauses, `(rib o v w)`. It needs lists of binders
   whose worlds fan out from one.
2. Binders of descriptions: type, region and effect variables in object
   code. A `letregion` template binds in the index language.
3. Keywords and trailmarks: evidence `(has w else)`, handed by the
   expander.
4. Datum transformers given an environment `(env w)`. Hygiene by
   parametricity; only a parse failure is left for the use.
5. Quotation, and `syntax-rules` elaborated into this core. When that
   works, the separate macro checker is not needed.
6. Layer 3: code indexed by its type as well, with GADT refinement.
7. A template's free references to its own module's definitions
   (`#%fx`-qualified names); only primitives today.
