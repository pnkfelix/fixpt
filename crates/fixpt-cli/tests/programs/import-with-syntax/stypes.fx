;; A file's syntax type (`TODO.md` §319), and a macro whose signature names
;; it.
(define-syntax two-names (syntax-type (symbol symbol)))
(define-syntax swapped (macro/addressed (two-names) expr) (syntax-rules ((_ (a b)) (list 'b 'a))))
