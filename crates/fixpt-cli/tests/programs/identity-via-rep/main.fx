;;; `#:identity-via-rep` (`TODO.md` §324) through a file's module: keys made
;;; of two of its types in a product, and `eqv?` on them.
(define cfa (load-module "lib.fx"))
(import cfa lam-of ctx-of (type lam ctx))
(define-type cell (productof (#:fn lam) (#:at ctx)))
(define cells (the (mapping cell int @t) (make-mapping (identity-of cell))))
(mapping-set! cells (product (#:fn (lam-of 1)) (#:at (ctx-of 2))) 12)
(list (mapping-ref cells (product (#:fn (lam-of 1)) (#:at (ctx-of 2))) 0)
      (mapping-ref cells (product (#:fn (lam-of 1)) (#:at (ctx-of 3))) 0)
      (if (eqv? (lam-of 5) (lam-of 5)) 1 0) (if (eqv? (lam-of 5) (lam-of 6)) 1 0))
