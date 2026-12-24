;; ! a int is expected here, and this is a string
;; Read where `u` is defined, as a plain name is (docs/fx26.md, "A
;; definition sees only the definitions before it"): the `t` then, `int`.
(define-type t int)
(define-type u (listof #%toplevel:t acyclic))
(define-type t string)
(define b u (list "x"))
