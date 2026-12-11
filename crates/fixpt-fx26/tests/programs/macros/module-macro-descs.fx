;; => (1 2 3 4 5 8 7 14 9)
;; A `module`'s macro used where the module is opened, its template naming the module's
;; descriptions (`TODO.md` §341, C's rest): one it shows, `(select m s)`; one it hides, through
;; its frame, by its alias there, `(select (with m frame) %ft:t)`: a type, a generative one, a
;; function of types, an effect. A generative type's conversions are values of the module's items
;; it never gives, so the frame holds them too. Through a module an expression makes, each
;; opening its own (`mk`), and through a path (`n`, a `let`'s: a global's is a gap of the
;; verifier's, `module-macro-frame-global.fx`).
(define m (module
  (define-type s int)
  (hide (define-type t int)
        (define-generative g int #:seal up-g #:unseal down-g)
        (define-type (f (a type)) (listof a acyclic))
        (define-effect e (read @h)))
  (define-syntax mk-s (syntax-rules ((_ x) (the s x))))
  (define-syntax mk-t (syntax-rules ((_ x) (the t x))))
  (define-syntax mk-f (syntax-rules ((_ x) (the (f int) (list x x)))))
  (define-syntax mk-g (syntax-rules ((_ x) (down-g (the g (up-g x))))))
  (define-syntax mk-e (syntax-rules ((_ x) ((the (subr e () int) (lambda () x))))))))
(define mk (lambda ((n int)) (module
  (hide (define-generative g int #:seal up-g #:unseal down-g) (define k g (up-g n)))
  (define-type s int)
  (define-syntax get (syntax-rules ((_) (down-g (the g k)))))
  (define-syntax two (syntax-rules ((_ x) (the s (* 2 x))))))))
(let ((n (module (define inner (mk 9)))))
  (list (with m (mk-s 1)) (with m (mk-t 2)) (with m (car (mk-f 3))) (with m (mk-g 4))
        (with m (mk-e 5)) (with (mk 3) (two 4)) (let ((q (mk 7))) (with q (get)))
        (with (mk 3) (two 7)) (with (with n inner) (get))))
