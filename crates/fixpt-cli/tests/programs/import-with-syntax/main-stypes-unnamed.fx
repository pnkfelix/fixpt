;; Only the file's `swapped`: its signature still names the file's type,
;; which this program has by no name.
(define st (load-module "stypes.fx"))
(import-with-syntax st (only swapped))
(define-syntax kept (macro/addressed (two-names) expr) (syntax-rules ((_ (a b)) (list 'a 'b))))
(list (swapped (x y)) (kept (p q)))
