;; => (2 6 1 30)
;; A macro named as a kernel's word (`TODO.md` §341, 2): it shadows the
;; form for the forms after it, a template written after it is its use
;; too, `#%fx::if` the kernel's form still, and a local binder shadows it as
;; it shadows any macro's name.
(define-syntax if (macro (_ expr expr expr) expr)
  (syntax-rules ((_ c a b) (cond (c b) (else a)))))
(define-syntax pick (macro (_ expr expr expr) expr) (syntax-rules ((_ c a b) (if c a b))))
(list (if #t 1 2) (pick #f 6 7) (#%fx::if #t 1 2)
      (let ((if (lambda ((a int) (b int)) (* a b)))) (if 5 6)))
