;; => 9
;; A `module`'s macro reaching a hidden function over a hidden abstract type through its frame
;; (`TODO.md` §341, C's rest, step 3), the module a call makes held in a global module's item. Its
;; `program` word verified: the stored module's type, its hidden type manifest, packed at it within
;; the checker's `(abs %hidden:g type)` (`TODO.md` §345).
(define mk (lambda ((n int)) (module
  (hide (define-generative g int #:seal up-g #:unseal down-g) (define k g (up-g n))
        (define get (subr pure (g) int) (lambda (x) (down-g x))))
  (define-syntax getk (syntax-rules ((_) (get k)))))))
(define n (module (define inner (mk 9))))
(with (with n inner) (getk))
