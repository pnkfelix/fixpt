;; ! a `oneof`'s members must be told apart by their shapes in the source
;; A symbol may be any name a binder may be: the two overlap.
(define-syntax f
  (macro/addressed ((oneof symbol bvar)) expr)
  (syntax-rules ((_ x) 1)))
(f a)
