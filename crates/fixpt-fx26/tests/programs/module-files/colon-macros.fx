;; A module file whose macros' names have `:` in them, one of them as an
;; instance named `a:b` of this file names another's (`colon-instances.fx`):
;; `d` writes `b:c`, which is not `c` of the instance `a:b`.
(module-parameters ((r region)))
(define count (ref int r) (new 0))
(define tick (subr (maxeff (read r) (write r)) (int) int)
  (lambda (k) (begin (set count (+ (get count) k)) (get count))))
(define-syntax c (macro (_) expr) (syntax-rules ((_) (tick 1))))
(define-syntax b:c (macro (_) expr) (syntax-rules ((_) (tick 1000))))
(define-syntax d (macro (_) expr) (syntax-rules ((_) (b:c))))
