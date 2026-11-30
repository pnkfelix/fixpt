;; The file's syntax type, imported with its macros: a signature of the
;; importer's names it too.
(define st (load-module "stypes.fx"))
(import-with-syntax st)
(define-syntax kept (macro/addressed (two-names) expr) (syntax-rules ((_ (a b)) (list 'a 'b))))
(list (swapped (x y)) (kept (p q)))
