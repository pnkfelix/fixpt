;; => (1 7 1 1 5 1 2 9 2 3 22 24 24)
;; A top-level `module`'s trailmark, alias and syntax type (`TODO.md`
;; §341, 5, C): each one binding, inside and where the module is opened, a
;; template's `mark` the module's wherever its use is; `choose` the
;; module's `pick` outside too, `my-if` the kernel's `if`. A binder of
;; `k` or of `m` between the use and the one a template means is renamed,
;; every one, not only the nearest: a lambda's parameter and a `let`'s in
;; the module's items, two `let`s of `m` at a use outside.
(define m (module
  (define k int 10)
  (define-syntax mark (trailmark))
  (define-syntax pick (macro (_ (oneof (trailmark mark) expr)) expr)
    (syntax-rules #:trailmarks (mark) ((_ mark) 1) ((_ e) e)))
  (define-syntax via (syntax-rules ((_) (pick mark))))
  (define-syntax choose pick)
  (define-syntax my-if if)
  (define-syntax two (syntax-type (expr expr)))
  (define-syntax add (macro (_ . two) expr) (syntax-rules ((_ a b) (+ a b))))
  (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))
  (define inner int (+ (pick mark) (via)))
  (define v int (my-if #t 3 4))
  (define g (lambda ((k int)) (+ 0 (twice k))))
  (hide (define h (lambda ((k int)) (let ((k (+ k 1))) (+ 0 (twice k))))))
  (define q int (h 1))))
(list (with m (pick mark)) (with m (pick 7)) (with m (via)) (with m (choose mark))
      (with m (let ((mark 5)) (pick mark))) (let ((mark 6)) (with m (pick mark)))
      (with m (my-if #f 1 2)) (with m (add 4 5)) m::inner m::v (m::g 1) m::q
      (with m (let ((m 1)) (let ((m 2)) (twice m)))))
