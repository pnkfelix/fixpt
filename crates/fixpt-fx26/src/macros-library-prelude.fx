;;; One checker for macros, step 2b: the library's constructors that no signature gives, put after
;;; what both front ends write of it (`macros/worlds.rs`'s `library`, `macros-templates.fx`'s
;;; `kernel-library`), whose types they are of; used by the elaborator (`macros/elaborate.rs`).

;; A reference to a use's binder: code of the world just after it, and no other (decision A).
(define* m-ref (poly ((a type) (b type)) (subr pure ((m-binder a b)) (m-code b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj up-m-code b) ((proj down-m-binder a b) x)))))
;; A use's place binder (`letrena`'s), which binds a description and a value of it: a reference
;; to the value, code of the world just after it, as `m-ref`'s.
(define* m-pref (poly ((a type) (b type)) (subr pure ((m-pbinder a b)) (m-code b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj up-m-code b) ((proj down-m-pbinder a b) x)))))
;; A use's description or place binder referred to in a description the template writes: a
;; description of the world just after it, moved where it is wanted as any description part is
;; (`m-desc-moved`).
(define* m-dref (poly ((a type) (b type)) (subr pure ((m-dbinder a b)) (m-desc b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj up-m-desc b) ((proj down-m-dbinder a b) x)))))
(define* m-pdref (poly ((a type) (b type)) (subr pure ((m-pbinder a b)) (m-desc b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj up-m-desc b) ((proj down-m-pbinder a b) x)))))
;; A name the template does not bind, read where the macro is defined, or a literal: code of any
;; world.
(define* m-free (poly ((w type)) (subr pure (datum) (m-code w)))
  (plambda ((w type)) (lambda (d) ((proj up-m-code w) d))))
;; A description the template writes, of no part: a description of any world.
(define* m-free-desc (poly ((w type)) (subr pure (datum) (m-desc w)))
  (plambda ((w type)) (lambda (d) ((proj up-m-desc w) d))))
;; A description where one of another world is wanted: Herman places a description part whatever
;; its scope (`placed`'s `(Type, Type)`), its names resolved where the expansion has it, by FX-26's
;; checker.
(define* m-desc-moved (poly ((a type) (b type)) (subr pure ((m-desc a)) (m-desc b)))
  (plambda ((a type) (b type)) (lambda (d) ((proj up-m-desc b) ((proj down-m-desc a) d)))))
;; A `lambda` the template writes, or an expression part, where a form takes a `lambda`: the
;; elaborator's word that it is one, or Herman's, that a use's is checked where it is.
(define* m-as-lambda (poly ((w type)) (subr pure ((m-code w)) (m-lambda-code w)))
  (plambda ((w type)) (lambda (c) ((proj up-m-lambda-code w) ((proj down-m-code w) c)))))
;; An identifier part (Herman's `id`) where an expression is wanted: a reference.
(define* m-ident-code (poly ((w type)) (subr pure ((m-ident w)) (m-code w)))
  (plambda ((w type)) (lambda (i) ((proj up-m-code w) ((proj down-m-ident w) i)))))
;; A name the template does not bind, where an identifier is wanted (a `select`'s module, a
;; `globals`' name): one of any world, read where the expansion has it, as `m-free`'s code.
(define* m-free-ident (poly ((w type)) (subr pure (datum) (m-ident w)))
  (plambda ((w type)) (lambda (d) ((proj up-m-ident w) d))))
;; A template's own binder, from world `a` to `b`: the world after it is the template's own, which
;; alone lies above the one before it (decision A): code of `a` may be placed in `b` (`m-weaken`).
;; A use's binder is an `m-binder`, and has no weakening.
(define-generative (m-own (a type) (b type)) symbol #:seal up-m-own #:unseal down-m-own)
;; An own binder made new, at world `s`: its world, rank 2, none but the template's.
(define* m-fresh
  (poly ((s type) (t type))
    (subr (maxeff (read @globals) gensym spin)
          ((poly ((w type)) (subr (maxeff (read @globals) gensym spin) ((m-own s w)) t)))
          t))
  (plambda ((s type) (t type))
    (lambda (k) ((proj k s) ((proj up-m-own s s) (gensym "t" 't))))))
(define* m-own-binder (poly ((a type) (b type)) (subr pure ((m-own a b)) (m-binder a b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj up-m-binder a b) ((proj down-m-own a b) x)))))
;; A template's own description or place binder (step 3): of the same token as a value's, made
;; new by `m-fresh`, which code of the world before it may be placed under as under any own binder
;; (`m-weaken`); the elaborator, which reads a template's names by their namespaces, names it by
;; `m-own-dref` in a description, and a place's by `m-own-ref` in an expression too.
(define* m-own-dbinder (poly ((a type) (b type)) (subr pure ((m-own a b)) (m-dbinder a b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj up-m-dbinder a b) ((proj down-m-own a b) x)))))
(define* m-own-pbinder (poly ((a type) (b type)) (subr pure ((m-own a b)) (m-pbinder a b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj up-m-pbinder a b) ((proj down-m-own a b) x)))))
(define* m-weaken (poly ((a type) (b type)) (subr pure ((m-own a b) (m-code a)) (m-code b)))
  (plambda ((a type) (b type)) (lambda (x c) ((proj up-m-code b) ((proj down-m-code a) c)))))
;; A use's binder placed past a template's own binder: the world after it the use's, which code
;; of the own binder's world never reaches (no weakening crosses a use's binder), and which no
;; code of it names the own binder in but by `m-own-ref`, whose name, fresh, nothing captures.
(define* m-weaken-binder
  (poly ((a type) (f type) (b type)) (subr pure ((m-own a f) (m-binder a b)) (m-binder f b)))
  (plambda ((a type) (f type) (b type))
    (lambda (o x) ((proj up-m-binder f b) ((proj down-m-binder a b) x)))))
;; World `w` in the scope of what lies before world `f`: `f` itself, or after a binder from a world
;; in it. Only a template's own binder is referred to by it (`m-own-ref`): a use's binder may
;; capture a use's name, never an own binder's, which is fresh.
(define-generative (m-in (f type) (w type)) unit #:seal up-m-in #:unseal down-m-in)
(define* m-in-refl (poly ((f type)) (subr pure () (m-in f f)))
  (plambda ((f type)) (lambda () ((proj up-m-in f f) #u))))
(define* m-in-own
  (poly ((f type) (a type) (b type)) (subr pure ((m-own a b) (m-in f a)) (m-in f b)))
  (plambda ((f type) (a type) (b type))
    (lambda (x e) ((proj up-m-in f b) ((proj down-m-in f a) e)))))
(define* m-in-binder
  (poly ((f type) (a type) (b type)) (subr pure ((m-binder a b) (m-in f a)) (m-in f b)))
  (plambda ((f type) (a type) (b type))
    (lambda (x e) ((proj up-m-in f b) ((proj down-m-in f a) e)))))
;; A template's own binder, from `x` to `f`, referred to where it is in scope, `w`.
(define* m-own-ref
  (poly ((x type) (f type) (w type)) (subr pure ((m-own x f) (m-in f w)) (m-code w)))
  (plambda ((x type) (f type) (w type))
    (lambda (o e) ((proj up-m-code w) ((proj down-m-own x f) o)))))
;; A template's own description or place binder, from `x` to `f`, named in a description of `w`,
;; where it is in scope: not moved, as a description part is, so that one named outside its scope
;; is refused, as a use's is (`m-dref`).
(define* m-own-dref
  (poly ((x type) (f type) (w type)) (subr pure ((m-own x f) (m-in f w)) (m-desc w)))
  (plambda ((x type) (f type) (w type))
    (lambda (o e) ((proj up-m-desc w) ((proj down-m-own x f) o)))))
;; Ellipses: a world the same as itself, where a cast (`m-famK-cast`) keeps one.
(define* m-refl (poly ((a type)) (subr pure () (m-same a a)))
  (plambda ((a type)) (lambda () ((proj up-m-same a a) #u))))
;; Code of a world the eliminator says is another (`m-same`), as a family's value is cast
;; (`m-famK-cast`): where a list of a use's binders placed past the template's own binders has no
;; element, its end, the group's, is where the group starts (`elaborate.rs`'s `UseLoop`).
(define* m-code-cast (poly ((a type) (b type)) (subr pure ((m-same a b) (m-code a)) (m-code b)))
  (plambda ((a type) (b type)) (lambda (q c) ((proj up-m-code b) ((proj down-m-code a) c)))))
;; Step 2f, a macro a template defines: its transformer as the expansion writes it, of the world
;; where it is defined (`m-rules`), each name from the template there code of that world.
(define-generative (m-rules (w type)) datum #:seal up-m-rules #:unseal down-m-rules)
(define* m-rules-word (poly ((w type)) (subr pure (datum) (m-rules w)))
  (plambda ((w type)) (lambda (d) ((proj up-m-rules w) d))))
(define* m-rules-pair (poly ((w type)) (subr pure ((m-rules w) (m-rules w)) (m-rules w)))
  (plambda ((w type))
    (lambda (a d)
      ((proj up-m-rules w) (cons ((proj down-m-rules w) a) ((proj down-m-rules w) d))))))
(define* m-code-rules (poly ((w type)) (subr pure ((m-code w)) (m-rules w)))
  (plambda ((w type)) (lambda (c) ((proj up-m-rules w) ((proj down-m-code w) c)))))
(define* m-define-syntax
  (poly ((a type) (b type)) (subr pure ((m-binder a b) (m-rules a)) (m-form a b)))
  (plambda ((a type) (b type))
    (lambda (n r)
      ((proj up-m-form a b)
       (cons 'define-syntax
             (cons ((proj down-m-binder a b) n) (cons ((proj down-m-rules a) r) '())))))))
(define* m-define-syntax/sig
  (poly ((a type) (b type)) (subr pure ((m-binder a b) datum (m-rules a)) (m-form a b)))
  (plambda ((a type) (b type))
    (lambda (n s r)
      ((proj up-m-form a b)
       (cons 'define-syntax
             (cons ((proj down-m-binder a b) n) (cons s (cons ((proj down-m-rules a) r) '()))))))))
;; The definition-site coercion: a name from outside the macro a template defines is code of the
;; world where it is defined, and its uses' expansions hold it whatever their world, the expander
;; resolving it where the `define-syntax` is (`FIXPT_MACRO_CONFIRM` confirms it as they are made).
(define* m-from-def (poly ((a type) (b type)) (subr pure ((m-code a)) (m-code b)))
  (plambda ((a type) (b type)) (lambda (c) ((proj up-m-code b) ((proj down-m-code a) c)))))
