;; => (22 22)
;; A `module`'s macro used where the module is opened, its template naming a value the module hides
;; (`TODO.md` §341, 5, C; C's rest, step 3): that value, through the module's frame.
(define m (module
  (hide (define k int 10))
  (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))
  (define f (lambda ((x int)) (twice x)))))
(list (m::f 1) (with m (twice 1)))
