;;; A template's value binder of a kernel's word (`TODO.md` §341, 2; the
;;; user's, 2026-12-09, "Let templates bind those words, yes"): a `let`'s
;;; and a `lambda`'s, renamed fresh where it is transcribed, so nothing at
;;; the use sees it; the template refers to it as a variable; its `else`
;;; and `if` the kernel's still.
(define-syntax squared-sum (macro (_ expr expr) expr)
  (syntax-rules ((_ a b) (let ((sum (+ a b))) (* sum sum)))))
(define-syntax sent (macro (_ expr) expr)
  (syntax-rules ((_ a) ((lambda ((send int)) (if (> send 10) (+ send 1) send)) a))))
(define-syntax pick (macro (_ expr expr expr) expr)
  (syntax-rules ((_ c a b) (let ((self c)) (cond ((not self) b) (else a))))))
(define* binders (subr spin (int) (listof int acyclic))
  (lambda (n)
    (let ((sum 100))
      (list (squared-sum n 2) sum (sent n) (pick (> n 2) 7 8)))))
(binders 3)
