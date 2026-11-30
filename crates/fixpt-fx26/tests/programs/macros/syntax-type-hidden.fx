;; ! `atom` is none
;; A macro of a syntax type's name hides it, as it hides a trailmark.
(define-syntax atom (syntax-rules ((_) 1)))
(define-syntax f (macro/addressed (atom) expr) (syntax-rules ((_ x) 'x)))
(f a)
