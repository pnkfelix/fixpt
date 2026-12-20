;;; The FX-26 parser's types, in FX-26: the trees it makes, its effects, and
;;; what it was given of the files a program loads. A module file of the
;;; reader's regions and the parser's own, as `parser.fx` is, which loads it
;;; at its own; it holds no state, so any client may load it too, and the
;;; loads are the same types (`TODO.md` §68).

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
;; The reader's types, at these regions, and what these use of them.
(hide (define reader-types ((proj (load-module "fx26:eager-reader-types.fx") rs re rm rc))))
(define-type syn (select reader-types syn))

;; What a parse may do: read what was read and build a tree
;; (`tree-builds`), keep what the files it loads define, and give up.
(define-effect tree-builds (maxeff (read @globals) spin (read rs) (alloc rs)))
(define-effect parses (maxeff tree-builds (write rs) (goto rp)))

(define-type syns-a (listof syn acyclic))
(define-type names (listof symbol acyclic))
;; What the expander relied on of a module a form opens, as it wrote it
;; (`#:relied`, `macros-shapes.fx`; `ast::Relied`): none written; not
;; known (`#f`); or the names references it found reached the module by
;; and found it gives, values' and descriptions'.
(define-datatype relied (rl-none) (rl-unknown) (rl-names names names))
;; What a module gives, as expansion needs it (`macros-shaper.fx`) (`macros/shapes.rs`'s
;; `Shape`): its values' names, each with its own shape where it is known
;; and a module's (or a function's that makes one), and its descriptions'
;; (types, effects, functions of descriptions), each with its own where it
;; is a module type's, and with its kind where it is known, in a list of one,
;; written as a definition of no body (`macros-tree.fx`'s `binder-kind`;
;; `DescKind`), a value's none; or a function's, its parameters' shapes and its
;; result's; or a cell's, `(ref T r)`, what it holds (never none), or a
;; product's, `(productof (f T) …)`, its fields' of known shapes (TODO §304,
;; Heist's should-work note, entry 17). A shape where it may not be known
;; is a list of none or one.
(define-datatype shape (sh-module members members macro-members)
  (sh-fun (listof shapes acyclic) shapes) (sh-cell shapes) (sh-product members))
(define-type shapes (listof shape acyclic))
;; A module's macros: each name with the name the expander has the macro by,
;; `%syntax:key:name`, which identifies it (`TODO.md` §341, 5, C).
(define-type macro-members (listof (tupleof symbol symbol) acyclic))
(define-type members (listof (tupleof symbol shapes syns-a) acyclic))

;;; ------------------------------------------------------------------ trees
;;; Each node ends with where it starts and ends, and which of the
;;; expressions there it is: 0 for the first, in the order of a walk of the
;;; program's trees that takes each node before what is in it, then 1, 2,
;;; … for those the parser made there besides (`number-tops`). The three
;;; are the expression's identity, by which what is found of it is kept
;;; (`docs/research/loads-and-places.md`). A list of none or one stands
;;; for something optional: a parameter's type, a tagcase's `else`.

;; What the checker found an operation takes, which only the types say:
;; an `extract`'s field, by position, or a blobref's, by its offset; a
;; blobref's scalar's or flat sum's layout, by its code; a flat array's
;; length and element size; the bytes a new blobref takes. Kept in the
;; operation's node once a compiler has put it there (`c-resolve-extracts`);
;; none, `nil`, until then.
(define-datatype k-datum
  (datum-field int) (datum-blobref-field int) (datum-layout int) (datum-array int int)
  (datum-fits int)
  ;; A field `placing-in` would make in its place made in the heap: the type
  ;; it is checked against is the heap's (`placed-field`).
  (datum-in-heap))
(define-type k-datums (listof k-datum acyclic))
;; A flat array's length `n` and element size, as the run time's primitives
;; take them, one operand (`fixpt_heap::layout::array_operand`), and taken
;; apart.
(define k-array-operand (subr pure (int int) int) (lambda (n size) (+ (* n 4294967296) size)))
(define k-array-length (subr pure (int) int) (lambda (o) (quotient o 4294967296)))
(define k-array-size (subr pure (int) int) (lambda (o) (modulo o 4294967296)))
;; The operand a primitive of a blobref operation takes for what the checker
;; found of it: a layout's code, an array's operand, a size; -1 if none.
(define k-datum-operand (subr pure (k-datums) int)
  (lambda (ds)
    (if (null? ds)
        -1
        (tagcase (car ds)
          (datum-field (i) i) (datum-blobref-field (o) o) (datum-layout (c) c)
          (datum-array (n size) (k-array-operand n size)) (datum-fits (s) s)
          (datum-in-heap () 0)))))

(define-datatype exp
  (e-var symbol int int int int)
  (e-int int int int int int)
  (e-bool bool int int int int)
  (e-str string int int int int)
  (e-char char int int int int)
  (e-float f64 int int int int)
  (e-sym symbol int int int int)
  ;; A quoted list or vector, `(%datum x)`, as the quote rewrites make it:
  ;; one constant, made once and interned (TODO §229).
  (e-quote syn int int int int)
  (e-unit int int int int)
  (e-lambda (listof (productof (1 symbol) (2 syns-a)) acyclic) exp int int int int)
  (e-app exp (listof exp acyclic) int int int int)
  (e-plambda syn exp int int int int)
  (e-proj exp syns-a int int int int)
  (e-if exp exp exp int int int int)
  (e-letrec (listof (productof (1 symbol) (2 syn) (3 exp)) acyclic) exp int int int int)
  (e-let (listof (productof (1 symbol) (2 exp)) acyclic) exp int int int int)
  (e-begin (listof exp acyclic) int int int int)
  (e-prompt exp exp exp int int int int)
  ;; `(letregion name body …)`, `(letrena name body …)` or `(letreap name
  ;; body …)`, or `(letfreeze name body …)`: what it makes besides the
  ;; region (0 nothing, 1 an arena, 2 a reap, 3 nothing, its region's data
  ;; frozen as it ends: `docs/research/places-and-regions.md`),
  ;; the region variable's name, the place a `letfreeze` freezes into
  ;; (`heap` unless given), and the body.
  (e-letregion int symbol symbol exp int int int int)
  ;; `(rlambda region (param …) body …)`: the region, and the `lambda`.
  (e-rlambda exp exp int int int int)
  (e-the syn exp int int int int)
  ;; `(convention C expression)`: the procedure converted to `C`.
  (e-convention syn exp int int int int)
  ;; A bloblet form, by name, with its field index, or -1, and its datum.
  (e-bloblet symbol int (listof exp acyclic) k-datums int int int int)
  (e-product (listof (productof (1 symbol) (2 exp)) acyclic) int int int int)
  ;; `(extract e label)`, and its datum.
  (e-extract exp symbol k-datums int int int int)
  (e-sum symbol exp int int int int)
  ;; Arms: the tag, whether it takes a product apart, the names, the body.
  ;; Then, as `e-extract`'s, its datum (a flat sum's layout).
  (e-tagcase exp (listof (productof (1 symbol) (2 bool) (3 names) (4 exp)) acyclic)
             (listof (productof (1 symbol) (2 exp)) acyclic) k-datums int int int int)
  ;; `(module item …)` (`docs/research/first-class-modules.md`): each item
  ;; what it is (0 `define-generative`, 1 `define-type`, 2 `define`, 3
  ;; `define-rec`), the names it defines, their types (a `define`'s, none or
  ;; one), and its expressions: the values, or an abstract type's two
  ;; conversions, each `(lambda (x) x)` spanning the item.
  (e-module (listof (productof (1 int) (2 names) (3 syns-a) (4 (listof exp acyclic))) acyclic)
            int int int int)
  ;; `(with module body …)`: the body, with the module's values in scope;
  ;; what the expander relied on of the module (`relied`).
  (e-with symbol exp int int int int relied)
  ;; A value made of a type where it is checked, which no program writes
  ;; (`TODO.md` §360): `(identity-of T)` of kind `identity`, `(rep-of T)` of
  ;; `rep`; its datum noted at it, which every machine runs it as.
  (e-materialize symbol syn int int int int))

;; A top-level form. A definition's type is a list of none or one; a
;; `define*`'s, of it and the `define*`.
(define-datatype top
  (t-define symbol syns-a exp int int)
  ;; `(define-rec (name type lambda) …)`: a top-level `letrec`.
  (t-define-rec (listof (productof (1 symbol) (2 syn) (3 exp)) acyclic) int int)
  (t-define-type syn syn int int)
  (t-define-effect syn syn int int)
  ;; `(define-convention name clause …)`: its name and the whole form, read
  ;; by the checker alone (`TODO.md` §97).
  (t-define-convention syn syn int int)
  ;; `(define-syscall name "host" type)` (required) or
  ;; `(define-optional-syscall …)`: whether required, and the whole form,
  ;; read by the checker alone, which expands it (`docs/research/syscalls.md`).
  (t-define-syscall bool syn int int)
  ;; `(define-generative head rep …)`: read by the checker alone; its two
  ;; conversions, named `names` (`seal`, `unseal`: `generative-conversions`),
  ;; follow it as definitions.
  (t-define-generative syn syn names int int)
  ;; A cost prediction's bound, `#:at-most E` (`parser-predict.fx`), checked
  ;; where it is: `E`, with the sizes in scope, each an `int`, the first
  ;; named first; or, if `E` does not parse, why not, "" if it does (`E`
  ;; then `#u` where it is), said where the Rust checker, which parses `E`
  ;; as it checks it, says it. It defines nothing and runs nothing.
  (t-cost-bound names exp string)
  (t-exp exp))

;; The trees' lists: of expressions, a `lambda`'s parameters, a `letrec`'s
;; and a `let`'s bindings, a `tagcase`'s arms, and top-level forms.
(define-type exp-list (listof exp acyclic))
(define-type param-list (listof (productof (1 symbol) (2 syns-a)) acyclic))
(define-type letrec-list (listof (productof (1 symbol) (2 syn) (3 exp)) acyclic))
(define-type let-list (listof (productof (1 symbol) (2 exp)) acyclic))
(define-type arm-list (listof (productof (1 symbol) (2 bool) (3 names) (4 exp)) acyclic))
(define-type top-list (listof top acyclic))
(define-type mod-item (productof (1 int) (2 names) (3 syns-a) (4 exp-list)))
(define-type mod-items (listof mod-item acyclic))

(define-datatype presult (p-ok (listof top acyclic)) (p-err string int int))
;; What a text's trees are numbered by (`parser-ids.fx`;
;; `docs/research/loads-and-places.md`, "Decided: three keys"): the mode,
;; 0 `path`, 1 `digest`, 2 `full`, 3 `validate`; the session's state the
;; text is read in; and the switches the checker is set to, as
;; `checked-settings` writes them. (`path`'s count is the parser's own,
;; which every text it reads goes on from: `walked-total`.)
(define-type keys (productof (1 int) (2 int) (3 string)))
;; Every key a walk gave, each `k` and its reading (not in `path`, whose
;; keys are their places in the walk): what the facts the checker written
;; in Rust numbers by place are given (`c-set-facts!`).
(define-type given (listof (productof (1 int) (2 int)) acyclic))
;; A parse; the session's state after it; the parser's count of
;; expressions walked before it; and the keys it gave, in the walk's order.
(define-type keyed (productof (1 presult) (2 int) (3 int) (4 given)))
;; How a parse numbered its trees, as the compiler takes it for the facts
;; numbered by their place in the walk (`c-set-facts!`): the mode, how many
;; the session walked before, and the keys given; mode -1, none to place.
(define-type numbering (productof (1 int) (2 int) (3 given)))

;; What the driver read for each `load-module` or `load-input`, by where
;; the form starts: the file's base (0 if it could not be read or read),
;; why not (`cannot read …`, or where in it reading failed), its path, its
;; forms, its text, the path from the program's directory, which names it
;; among the loads that are one (`TODO.md` §68), and whether the forms are
;; not the file's but the one expression its `.fasl` is read as
;; (`docs/research/fasl.md`).
(define-type loaded-file
  (productof (1 int) (2 int) (3 string) (4 string) (5 syns-a) (6 string) (7 string) (8 bool)))
(define-type loaded-files (listof loaded-file acyclic))
