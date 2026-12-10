;; => (22 24 30 10 64 122 1 4 6 9 10 12 16 22 24 7 12 10)
;; A `module`'s macros wherever the program writes the `module` (`TODO.md` §341, C's rest, step
;; 2): bound by a `let`, made by a `lambda`, an item of another; each in force in its items, and
;; where its module is opened its template's values the module's through the path the use came
;; by, `(with P k)`, whichever module `P` holds: `i`'s `k` for `i`'s use, `j`'s for `j`'s, a
;; binder at the use of `P`'s first name renamed (`let ((m 5) …)`, `g`'s `m`, `p`'s). One of a
;; module's macros used by another's template comes by the same path (`quad`); a hidden one,
;; the items' alone (`secret`); the module's own `twice` shadows the program's in its items, and
;; a parameter named `twice` shadows it there. A module included by another opens it for the
;; items after it (`o`); a module's macro's template uses a macro of a module around it, in its
;; items (`inc2`); a top-level module bound by a `let` too (`m0`).
(define-syntax twice (syntax-rules ((_ e) (+ e e))))
(define l1 (let ((m (module (define k int 10)
                            (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))
                            (define z int (twice 1)))))
             (with m z)))
(define l2 (let ((m (module (define k int 10)
                            (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k))))))))
             (with m (twice 2))))
(define l3 (let ((m (module (define k int 10)
                            (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k))))))))
             (with m (let ((m 5) (k 7)) (twice m)))))
(define mk (lambda ((a int))
  (module
    (define k int a)
    (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))
    (define-syntax quad (syntax-rules ((_ e) (twice (twice e)))))
    (hide (define-syntax secret (syntax-rules ((_) k))))
    (define s int (secret))
    (define z int (twice 1))
    (define w (lambda ((twice int)) twice)))))
(define i (mk 1))
(define j (mk 10))
(define m (mk 4))
(define o (module (include m) (define y int (twice 1)) (define g (lambda ((m int)) (twice m)))))
(define p (module (define n m)))
(define q (module
  (define r (module (define k int 10) (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))))
  (define y int (with r (twice 1)))))
(define u (module
  (define-syntax inc (syntax-rules ((_ e) (+ e 1))))
  (define v (module (define-syntax inc2 (syntax-rules ((_ e) (inc (inc e)))))
                    (define z int (inc2 5))))
  (define y int (with v z))))
(define m0 (module (define k int 5) (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))))
(list l1 l2 l3 (with i (quad 1)) (with j (quad 1)) (with i (twice (with j (quad 0)))) (with i s)
      (with i z) (twice 3) ((with i w) 9) (with o y) ((with o g) 2) (with (with p n) (twice 4))
      (with q y) (with q (with r (twice 2))) (with u y)
      (let ((p m0)) (with p (twice 1))) (let ((p m0)) (with p (let ((p 0)) (twice p)))))
