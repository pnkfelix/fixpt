;; => (7 9 13 7 3 6 5 5)
;; A `module`'s macro, the module in what a `with` or `include` of known shape opens (`TODO.md`
;; §341, C's rest): a value it gives that a template names is bound around the module, reached
;; where the module is opened through its frame (`o`'s `c`, not the global's, which a `let` at the
;; use does not capture); one it does not give is the global (`d`). A `let` nearer than the
;; `with` (`o2`), a parameter's (`mk`), a parameter's module (`mk2`), a module around's `include`
;; (`o4`). In its items, a template's item of the module's own is that one, the `with` beyond it
;; (`o5`).
(define c int 100)
(define d int 4)
(define lib (module (define c int 3)))
(define o (with lib (module (define-syntax getc (syntax-rules ((_) (+ c d)))))))
(define o2 (with lib (let ((c 9)) (module (define-syntax getc (syntax-rules ((_) c)))))))
(define mk (lambda ((n int)) (with lib (module (define-syntax g (syntax-rules ((_) (+ c n))))))))
(define mk2 (lambda ((l (moduleof (val c int))))
  (with l (module (define-syntax getc (syntax-rules ((_) c)))))))
(define o4 (module (include lib)
  (define n (module (define-syntax getc (syntax-rules ((_) c)))))))
(define o5 (with lib (module (define c int 5) (define-syntax getc (syntax-rules ((_) c)))
                             (define z int (getc)))))
(list (with o (getc)) (with o2 (getc)) (let ((x (mk 10))) (with x (g)))
      (let ((c 0)) (with o (getc))) (with (with o4 n) (getc))
      (let ((x (mk2 (module (define c int 6))))) (with x (getc)))
      (with o5 (getc)) (with o5 z))
