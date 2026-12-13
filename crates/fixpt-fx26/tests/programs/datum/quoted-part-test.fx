;; => (1 0 0 1)
;; A type test of a quoted list's part, where a branch is (`TODO.md` §343):
;; the register compilers, the Rust one and the one written in FX-26, make
;; the same register code of it.
(define* f (subr spin (int) (listof int acyclic))
  (lambda (n)
    (list (if (symbol? (car '(a))) 1 0) (if (null? (car '(()))) 0 1) (if (pair? (car '((a)))) 0 1)
          (if (symbol? (car '(1))) 0 1))))
(f 1)
