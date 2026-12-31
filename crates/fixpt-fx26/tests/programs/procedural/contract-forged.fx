;; => 6
;; A contract's binder renamed for its check (`TODO.md` §366): `let1`'s `x`
;; is `§contract:0:x` in the parts in its scope, a name no program writes;
;; the program's own `%contract:0:x`, the spelling it had, is the
;; program's global, which the body reads. Before, the body's was taken
;; for the binder's: "its expansion depends on how its use's bound names
;; are spelled".
(define-syntax let1
  (macro (_ (p1 @ bvar expr) p2 @ expr) expr (bind p1 in p2))
  (er-macro-transformer
    (lambda (form rename compare)
      (let ((xe (car (cdr form))) (body (car (cdr (cdr form)))))
        `(,(rename 'let) ((,(car xe) ,(car (cdr xe)))) ,body)))))
(define %contract:0:x int 5)
(let1 (x "s") (+ %contract:0:x 1))
