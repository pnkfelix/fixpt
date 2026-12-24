# A type defined again: types under the redefinition rule

Status: a proposal, for the user's review (2026-12-24, `TODO.md` §368).
Nothing here is built.

History: kayak asked (`docs/requests/fixpt-toplevel-type-late.md` in
kayak, branch `work/c929`, `be76769ac1`) what `#%toplevel` means in a type
definition's body, and passed on the user's idea of a type name "late
bound", read at each use. The first ask is settled (b4f8367c: read where
the type is defined, in both checkers). The user then asked (2026-12-24)
whether something "definition-dependent", "reupdated in response to the
global type definition changing, like a spreadsheet cell", is wanted, or
whether modules and `dlambda` serve better. This note is the answer the
user asked to have written up.

## Where things stand

**Values follow their definitions; types do not.** docs/fx26.md,
"Redefinition (2026-09-28)": a value's uses "always refer to what it is
now". A second `define` at a type every use can take assigns the global.
At any other type it makes a new global, and every earlier definition that
uses the name is checked again, in order: each that still checks is
defined again, each that does not is broken until defined again. At the
REPL these re-runs wait, and the definitions are out of date
(`,list-outdated`, `,rerun-outdated`).

A type is read once, where it is defined. Run at the REPL today (the
build at b4f8367c, `fixpt repl`):

```
fx26> (define-type t int)                         t = int
fx26> (define-type u (listof t acyclic))          u = (listof int acyclic)
fx26> (define b u (list 5))                       b : u ! pure
fx26> (define f (subr pure (t) t) (lambda (x) x)) f : (subr pure (int) int) ! pure
fx26> (define-type t string)                      t = string
fx26> (f "x")        argument 1 is a string, where a int is expected
fx26> (define c u (list "y"))   a int is expected here, and this is a string
fx26> (define-type u (listof t acyclic))          u = (listof string acyclic)
fx26> (define d u (list "y"))                     d : u ! pure
```

Nothing is out of date after line 5, and `u` still means the old `t`
until it is defined again by hand. In a file there is a third reading: a
name `define-type` defines twice is seen by every *value* at its last
definition, even a value before it (kayak's h3; docs/fx26.md, "A
definition sees only the definitions before it"), and `fixpt` warns.

So a type name is read early, a value name late, and a value's type in a
file at the end. That is the inconsistency kayak's request comes from.

## Two needs, kept apart

1. **Changing a program as it is written**: `t` is redefined, and what was
   built on `t` should follow it. This is about editing, at the REPL above
   all, the spreadsheet the user describes.
2. **Code meant for several `t`**: one definition of `u` that serves for
   whichever `t` its user has. This is about abstraction.

The proposal is to meet the first with a rule and the second with what the
language has. It adds no construct.

## The proposal: a type defined again, by the value rule

**A type name is read where it is used, and its redefinition is pushed
forward through what depends on it**, as a value's is:

- **Each form sees the type in force at that form.** This replaces "every
  value sees the last" for a name defined twice in a file. A form after
  the redefinition sees the new type. One before it sees the old one, until
  the redefinition reaches it.
- **Defining `t` again at the same type changes nothing.** Two type
  definitions are the same when the checker takes them as equal, as two
  structural types are today. Subtyping does not enter, unlike a value's
  redefinition: a type name stands in both directions, as an argument and
  as a result. So no rule like "a type every use can take" applies.
- **Defining it at another type re-reads every type definition that names
  it**, in order, and so on through those that name these (`u` of `t`,
  `w` of `u`). A re-read definition that no longer reads (a family given
  the wrong kind, say) is broken, as a value is.
- **Then every definition that names any of those types is checked
  again**, in order, by the value rule: its declared type, and its body's
  annotations (`the`, a `lambda`'s parameters, a `let`'s types). Each that
  still checks is defined again right there. Each that does not is broken.
  At the REPL these wait, out of date, as a value's re-runs do.

Under this rule, kayak's example and the run above become:

```
(define-type t int)
(define-type u (listof t acyclic))
(define b u (list 5))                  ; (listof int acyclic)
(define f (subr pure (t) t) (lambda (x) x))
(define-type t string)                 ; u re-read: (listof string acyclic);
                                       ; b, f checked again: b broken
                                       ; ((list 5) is no list of strings),
                                       ; f defined again, (subr pure (string) string)
(f "x")                                ; "x"
(define c u (list "y"))                ; (listof string acyclic)
```

At the REPL, the line after `(define-type t string)` would say that `b`
and `f` are out of date, and `,rerun-outdated` would leave `b` broken and
`f` defined again.

## Why it is sound

The value rule's promise carries over unchanged: **nothing ever reads a
value at a type it was not checked at.** A definition checked again runs
again. Its value is new, made at the type it was checked at. Its old value
lives on only where something held it: a closure, a data structure, an
out-of-date definition at the REPL. Each of those was checked against the
old type and keeps it, as code holding an old procedure keeps the old
global today.

**Generative types, datatypes and modules with abstract types** are already
new types each time they are defined (docs/fx26.md, the module rule of
2026-11-22, "aggressively invalidate"). Re-reading one makes a new one.
Values of the old one keep the old type, and the two never meet: they are
different types, however alike they are written. A datatype's
constructors are values, so they are defined again with it and come under
the value rule.

**What the checker keeps of a type by identity** has to follow. A data
type whose definition is done is noted once, by identity, so that
substitution leaves it itself (`closed_named`, `k-closed-named`;
docs/fx26.md, around "Naming is by identity"). A redefinition must make
the re-read type a new identity, never patch the old one in place, or a
type kept in an old value would change under it.

## What it costs

- **Dependencies on type names.** The checker records the global value
  names each definition uses. It would also have to record the type,
  effect and description names each one uses: in its declared type, in its
  body's annotations, and through the type definitions it names. Both
  checkers need this, and the FX-26 evaluator too, as far as it checks.
- **Declared ahead.** Types defined once are declared ahead, so that they
  may refer to each other in any order. A name defined twice is not
  declared ahead today, and that stays. What changes is only what a value
  sees of it.
- **Messages.** A type is shown by its name (`b : u`). Once `u` has been
  defined again, an old value's type and the new `u` would print alike.
  Where both are in play, the old one should print expanded, or with a mark
  saying it is the earlier `u`.
- **A cascade.** Redefining a type used everywhere checks everything again.
  The REPL's waiting re-runs (`TODO.md` §29) already cover this for values,
  and serve as they are.
- **Modules** refuse a type defined twice, and still would. The rule is for
  the top level, in files and at the REPL.

## The second need: `dlambda` and modules

Code meant for several `t` should say so in its type, where it is checked
once per instantiation and nothing global is invalidated:

- **`dlambda`**, when one type varies: `(define-type u (dlambda ((t type))
  (listof t acyclic)))`, and each use gives its `t`, `(u int)`.
- **A module**, when several definitions share the choice: its types are
  given or abstract, and a new choice is a new instance, with its own
  types, explicitly.

Both keep one meaning per name at a time, and the dependence is written
where it is used.

## What this leaves out: per-use late binding

kayak's (2): a marked name in a type definition's body, read at each use
against the top level as that use is checked, the user's `(global-type
t)`. In a program, `b` would be a `u` of ints and `c` a `u` of strings,
both live: `u` would have two meanings at once. `(define d u b)` would fail
with a message about a `u` that is not a `u`. A reader of the code cannot
tell from `u` which one they have. The spreadsheet rule gives the same
"follows the redefinition" behaviour with one meaning per name at a time,
and `dlambda` gives several meanings, each written in the type. Neither
needs the mark, and the mark would not be `#%toplevel` in any case: a
template's free description names expand to it, so every type a macro
defines would turn late.

Unless a case turns up that neither covers, the late mark is left out.

## kayak's questions, answered by this

1. *Is `#%toplevel` in a type definition read late?* No: it says whose
   name, not when (b4f8367c). Under this proposal, every type name would
   follow redefinitions, `#%toplevel`'s included, by the rule above, not by
   a mark.
2. *h3, a value seeing a `t` defined after it?* Under this proposal, no:
   each form sees the type in force at that form. Today, yes, as
   documented.
3. *The REPL?* A type's redefinition leaves out of date what depends on
   it, as a value's does, and `,rerun-outdated` brings each up to date or
   leaves it broken.

## Steps, if taken

1. Record type-name dependencies, in both checkers: names in declared
   types, in body annotations, and through type definitions.
2. Re-read dependent type definitions on a redefinition, each as a new
   identity. Check again the definitions that depend on them, through the
   value rule's machinery, or leave them out of date at the REPL.
3. Each form sees the newest type at that form. Drop "every value sees the
   last", and the warning with it.
4. Print an old type distinctly where the new one of its name is in play.
5. Tests, in files and at the REPL, compared character for character
   between the two front ends: the example above, a datatype defined again
   with old values held, a family re-read at the wrong kind, a cascade
   through `w` of `u` of `t`.
