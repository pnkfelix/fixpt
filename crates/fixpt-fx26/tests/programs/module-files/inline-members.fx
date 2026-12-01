;;; Members a `.fasl` keeps to be inlined where a program calls them
;;; (`TODO.md` §326, stage 2): small lambdas naming only standard
;;; operations, typed or not, of literals, `let`, `begin`, `if` and `the`;
;;; and two it does not keep, one naming another member and one making a
;;; closure (`fixpt-cli/tests/fasl.rs`).
(define lit-var (subr pure (int) int) (lambda (l) (arithmetic-shift l -1)))
(define lit-neg (subr pure (int) int) (lambda (l) (bitwise-xor l 1)))
(define* lit-negative? (subr pure (int) bool) (lambda (l) (= 1 (bitwise-and l 1))))
(define twice (lambda ((x int)) (let ((y (+ x x))) (begin y))))
(define pick (subr pure (int) int) (lambda (n) (if (< n 0) (the int 0) n)))
(define greet (subr pure () string) (lambda () "hi \"there\""))
(define flip (subr pure (int) int) (lambda (l) (lit-neg l)))
(define adder (subr pure (int) (subr pure (int) int)) (lambda (n) (lambda (x) (+ x n))))
