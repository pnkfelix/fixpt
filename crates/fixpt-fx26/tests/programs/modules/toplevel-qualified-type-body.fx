;; => (5)
;; `#%toplevel:t` in a type definition's body is the top level's `t`, as
;; elsewhere: here `int`, declared ahead; the family's parameter `t` hidden.
(define-type u (listof #%toplevel:t acyclic))
(define-type t int)
(define-type (fam (t type)) (listof #%toplevel:t acyclic))
(define b (fam string) (list 5))
(define c u b)
c
