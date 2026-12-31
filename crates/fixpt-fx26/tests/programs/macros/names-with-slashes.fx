;; => 38
;; A name may have `/`s and digits of its own: `pick/1` is a macro of its
;; own, not `pick`'s second member. The library names a choice's member
;; apart from any name (`u0-pick`, `u1-pick`, `u-pick/1`), never reading
;; the member back out of a name.
(define-syntax pick
  (macro (_ . (union (expr) (expr expr))) expr)
  (syntax-rules ((_ a) (+ a 1)) ((_ a b) (* a b))))
(define-syntax pick/1
  (macro (_ expr) expr)
  (syntax-rules ((_ a) (- a 3))))
(define-syntax all-three
  (macro (_ expr expr expr) expr)
  (syntax-rules ((_ x y z) (+ (pick x) (+ (pick y 2) (pick/1 z))))))
(all-three 10 10 10)
