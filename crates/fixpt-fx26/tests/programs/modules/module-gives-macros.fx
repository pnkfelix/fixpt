;; => (22 22 60 40 5 22 26 20 11 21)
;; A top-level `module`'s `define-syntax` (`TODO.md` §341, 5, C): its
;; macro is the module's items', its template's `k` theirs, and a shape
;; member, which `with`, `include` and `extend` of the module bring, its
;; `k` the module's whatever the use's is named; `quad` uses `twice`, the
;; module's at either place; a program's `twice` apart; a binder at the
;; use of the module's name, renamed; `hidden` the items' alone. A module
;; that includes `m` gives none of its macros, so far.
(define k int 1000)
(define m (module
  (define k int 10)
  (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))
  (define-syntax quad (syntax-rules ((_ e) (twice (twice e)))))
  (hide (define-syntax hidden (syntax-rules ((_ e) (+ e 1)))))
  (define f (lambda ((x int)) (+ 0 (twice x))))
  (define g (lambda ((x int)) (+ 0 (hidden (quad x)))))
  (define top (lambda ((x int)) (+ x k)))))
(define twice int 5)
(define n (module (include m) (define h (lambda ((x int)) (+ 0 (twice (- x k)))))))
(define e (extend m (module (define j int 3))))
(define p m)
(list (m::f 1) (with m (twice 1)) (with m (quad 0)) (let ((k 3)) (with m (twice k))) twice
      (let ((m 1)) (with p (twice m))) (with e (twice j)) (n::h 10) (m::top 1) (m::g -10))
