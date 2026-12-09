;;; `else` a binding (`TODO.md` §341, 2; the user's, 2026-12-09, "Yes" to
;;; R6RS's reading): where a binder around a `cond` binds `else`, or the
;;; top level defines it, `(else e)` is a clause whose test is the
;;; variable, and `#%fx::else` the form's last clause; a template's `else`
;;; the form's wherever its use is, by hygiene; elsewhere as before.
(define-syntax either (macro (_ expr expr expr) expr)
  (syntax-rules ((_ c a b) (cond ((not c) b) (else a)))))
(define* elses (subr spin (bool) (listof int acyclic))
  (lambda (b)
    (list (let ((else b)) (cond (else 1) (#%fx::else 2)))
          (let ((else (not b))) (either b 3 4))
          (case 5 ((5) 6) (#%fx::else 7))
          (cond ((not b) 8) (else 9)))))
(append (elses #t) (elses #f))
