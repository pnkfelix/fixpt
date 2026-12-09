;;; Local binders of the kernel's words (`TODO.md` §341, 1; `docs/fx26.md`,
;;; "A kernel's word bound"): a `let`'s, a `lambda`'s, a `let*`'s, a
;;; `letrec`'s or a `tagcase` arm's binder of a form's name shadows the form
;;; in its scope, where a list the name heads is an application of the
;;; value; outside it the form, and in what a macro's template writes, by
;;; hygiene, wherever its use is.
(define-syntax pick (macro (_ expr expr expr) expr) (syntax-rules ((_ c a b) (if c a b))))
(define three (subr pure (int int int) int) (lambda (a b c) (+ a (+ b c))))
(define* shadowed (subr spin (int) (listof int acyclic))
  (lambda (n)
    (list
     ;; `if` a procedure of three, and the template's `if` the form.
     (let ((if three)) (+ (if 1 2 3) (pick (> n 0) 10 20)))
     ;; A parameter named `sum`; `lambda` a `let*`'s, its next clause's.
     ((lambda ((sum (subr pure (int) int))) (sum n)) (lambda ((x int)) (* x 2)))
     (let* ((lambda (lambda ((x int)) (+ x 100))) (y (lambda 1))) y)
     ;; `quote` a `letrec`'s, called in its own lambda.
     (letrec ((quote (subr spin (int) int)
                     (lambda (k) (if (= k 0) 0 (+ 1 (quote (- k 1)))))))
       (quote 5))
     ;; `cond` an arm's.
     (tagcase (sum #:a (lambda ((x int)) (- x 1))) (#:a cond (cond 10)))
     ;; Outside every binder, the forms.
     (if (> n 0) (cond ((= n 1) 1) (else 2)) 3))))
(shadowed 1)
