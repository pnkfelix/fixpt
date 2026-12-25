;; ! argument 1 is a outer.a.b..t, where a outer.|a.b|..t is expected
;; Refused (`TODO.md` §366): a member named `a.b` and the member `b` of
;; member `a` are two paths, their abstract types two. Accepted before, by
;; both checkers: the paths' names, joined with `.`, were one, so `len`
;; took the `int` of the other module for its `string` (a segfault).
(define outer
  (module
    (define a (module (define b (module
      (define-generative t int #:seal up #:unseal down)
      (define zero t (up 12345))))))
    (define a.b (module
      (define-generative t string #:seal up #:unseal down)
      (define len (subr pure (t) int) (lambda (c) (string-length (down c))))))))
((with (with outer a.b) len) (with (with (with outer a) b) zero))
