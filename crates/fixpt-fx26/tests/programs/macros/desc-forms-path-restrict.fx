;; => 2
;; A `select` of a path, `(with m a)`, and a `restrict`, a template writes:
;; placed by the scopes of the kernel's forms of descriptions
;; (`description-forms`), the path's base a value, its label and the
;; restrict's names written as they are.
(define-syntax counter-of
  (macro (_ id) desc)
  (syntax-rules ((_ m) (select (with m a) t))))
(define-syntax counting
  (macro (_ desc) desc)
  (syntax-rules ((_ s) (restrict s t inc value))))
(define-type counter-sig
  (moduleof (abs t type) (val zero t) (val inc (subr pure (t) t)) (val value (subr pure (t) int))))
(define outer
  (module
    (define a
      (module
        (define-generative t int #:seal up #:unseal down)
        (define zero t (up 0))
        (define inc (subr pure (t) t) (lambda (c) (up (+ (down c) 1))))
        (define value (subr pure (t) int) (lambda (c) (down c)))))))
(define once
  (lambda ((m (counting counter-sig)) (c (select m t))) ((with m value) ((with m inc) c))))
(define start (counter-of outer) ((with (with outer a) inc) (with (with outer a) zero)))
(let ((m (with outer a))) (once m start))
