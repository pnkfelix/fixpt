;; ! `atom` names no trailmark here
;; A syntax type is no trailmark.
(define-syntax f (macro/addressed ((trailmark atom)) expr)
  (syntax-rules #:trailmarks (atom) ((_ atom) 1)))
(f atom)
