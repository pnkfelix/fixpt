;; ! a `module`'s `define-syntax` is one of a program's top-level `(define name (module …))`, for now
;; A `module`'s `define-syntax` is a top-level module's alone, so far
;; (`TODO.md` §341, 5, C): not a module's within another's.
(define o (module (define m (module (define-syntax twice (syntax-rules ((_ e) (* 2 e))))))))
0
