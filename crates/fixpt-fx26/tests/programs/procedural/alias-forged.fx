;; => (1000 2000)
;; A transformer's name spelled as another expansion's alias (`TODO.md`
;; §366): `bind-def`'s `rename`d `tmp` is `§~1570682455.1:tmp`, an alias
;; of its expansion, which only `rename` makes; `peek` writes
;; `'%~1570682455.1:tmp`, which was that spelling, and `peek-made` makes
;; `"§~1570682455.1:tmp"` a symbol: each the program's own name, its own
;; global. Before, `peek`'s was taken for the alias, captured by the macro's
;; `define`, which took over the program's global: `(1 …)`.
(define-syntax bind-def
  (er-macro-transformer
    (lambda (form rename compare)
      `(,(rename 'begin) (,(rename 'define) ,(rename 'tmp) 1)
        (,(rename 'define) r ,(car (cdr form)))))))
(define-syntax peek (er-macro-transformer (lambda (form rename compare) '%~1570682455.1:tmp)))
(define-syntax peek-made
  (er-macro-transformer (lambda (form rename compare) (string->symbol "§~1570682455.1:tmp"))))
(define %~1570682455.1:tmp int 1000)
(define |§~1570682455.1:tmp| int 2000)
(bind-def (list (peek) (peek-made)))
r
