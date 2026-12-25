;; => 1001
;; A raw symbol spelled as hygiene once spelled a binder it renamed,
;; `%x~K.N` (`TODO.md` §366), named by an er-macro inside a module's macro
;; use: the global of that name, as no renamed binder is spelled so (each
;; is `§x~K.N`, which no program writes). Before, the use's `x`, renamed
;; `%x~1774713794.1`, captured it: 6.
(define %x~1774713794.1 int 1000)
(define-syntax peek (er-macro-transformer (lambda (form rename compare) '%x~1774713794.1)))
(define mm (module (define x int 1) (define-syntax m (syntax-rules ((_ e) (+ x e))))
                   (define y int (let ((x 5)) (m (peek))))))
(with mm y)
