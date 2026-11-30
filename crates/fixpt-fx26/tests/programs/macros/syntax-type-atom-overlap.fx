;; ! a `oneof`'s members must be told apart by their shapes in the source
;; `atom` has a symbol in it, which a binder may be.
(define-syntax f (macro/addressed ((oneof atom bvar)) expr) (syntax-rules ((_ x) 1)))
(f a)
