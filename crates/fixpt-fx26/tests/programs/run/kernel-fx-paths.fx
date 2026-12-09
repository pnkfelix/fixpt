;;; `#%fx::w`, the kernel's form `w` wherever `w` is bound (`TODO.md` §341,
;;; 2; `docs/fx26.md`, "A kernel's word bound"): past a top-level
;;; definition of `if`, a local binder of `let`, in a template where the
;;; use binds `if`, at the top level as `define`; quoted, a symbol.
(define if (subr pure (int int int) int) (lambda (a b c) (+ a (+ b c))))
(define-syntax pick (macro (_ expr expr expr) expr)
  (syntax-rules ((_ c a b) (#%fx::if c a b))))
(#%fx::define twice (subr pure (int) int) (lambda (n) (* 2 n)))
(define* paths (subr spin (int) (listof int acyclic))
  (lambda (n)
    (list (if 1 2 n)
          (#%fx::if (> n 0) 10 20)
          (let ((let 5)) (#%fx::let ((x let)) (+ x n)))
          (let ((if 0)) (pick (> n 9) 7 8))
          (#%fx::cond ((= n 0) 1) (else (twice n))))))
(cons (#%fx::if (equal? (car '(#%fx::if)) '#%fx::if) 1 0) (paths 3))
