;; => 1000
;; A template's local binder's fresh name (`TODO.md` §366): `with-tmp`'s
;; `tmp` is `§tmp:1669246730.1`; `peek` writes `'%tmp:1669246730.1`, the
;; spelling it had, which the use places in `tmp`'s scope: the program's
;; own global, not the macro's local. Before, the local captured it: 1.
(define-syntax with-tmp (macro (_ expr) expr) (syntax-rules ((_ e) (let ((tmp 1)) e))))
(define-syntax peek (er-macro-transformer (lambda (form rename compare) '%tmp:1669246730.1)))
(define %tmp:1669246730.1 int 1000)
(with-tmp (peek))
