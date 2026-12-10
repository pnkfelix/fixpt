;; => (2 4 6 5 0 3)
;; An alias of `else`, `(define-syntax my-else else)` (`TODO.md` §341, 5,
;; B): bound to `else`'s trailmark, so where a kernel's form reads `else`
;; (`cond`, `case`), and where a macro's `#:trailmarks (else)` does, it is
;; `else`, matched by its binding; a local binder of it shadows it, a test
;; there.
(define-syntax my-else else)
(define-syntax pick (syntax-rules #:trailmarks (else) ((_ else e) e) ((_ x e) 0)))
(list (cond (#f 1) (my-else 2))
      (case 3 ((1) 0) (my-else 4))
      (cond (#f 1) (#%fx::else 6))
      (pick my-else 5) (pick 1 5)
      (let ((my-else #f)) (cond (my-else 1) (else 3))))
