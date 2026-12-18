;;; One checker for macros, step 2b: the library's constructors that no signature gives, put after
;;; what both front ends write of it (`macros/worlds.rs`'s `library`, `macros-templates.fx`'s
;;; `kernel-library`), whose types they are of; used by the elaborator (`macros/elaborate.rs`).

;; A reference to a use's binder: code of the world just after it, and no other (decision A).
(define* m-ref (poly ((a type) (b type)) (subr pure ((m-binder a b)) (m-code b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj up-m-code b) ((proj down-m-binder a b) x)))))
;; A name the template does not bind, read where the macro is defined, or a literal: code of any
;; world.
(define* m-free (poly ((w type)) (subr pure (datum) (m-code w)))
  (plambda ((w type)) (lambda (d) ((proj up-m-code w) d))))
;; A description the template writes, of no part: a description of any world.
(define* m-free-desc (poly ((w type)) (subr pure (datum) (m-desc w)))
  (plambda ((w type)) (lambda (d) ((proj up-m-desc w) d))))
;; A `lambda` the template writes, or an expression part, where a form takes a `lambda`: the
;; elaborator's word that it is one, or Herman's, that a use's is checked where it is.
(define* m-as-lambda (poly ((w type)) (subr pure ((m-code w)) (m-lambda-code w)))
  (plambda ((w type)) (lambda (c) ((proj up-m-lambda-code w) ((proj down-m-code w) c)))))
;; An identifier part (Herman's `id`) where an expression is wanted: a reference.
(define* m-ident-code (poly ((w type)) (subr pure ((m-ident w)) (m-code w)))
  (plambda ((w type)) (lambda (i) ((proj up-m-code w) ((proj down-m-ident w) i)))))
