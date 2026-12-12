;; => (1 2 3 4 6)
;; A `module`'s macro, the module in what a `with` of known shape opens (`TODO.md` §341, C's
;; rest): a description that `with` gives, which a template names, through the module's frame, by
;; its alias there, of the kind the shape of what the `with` opens carries: of a module's items, a
;; type, a function of types, an effect; an abstract type of the `moduleof` a parameter is
;; declared at. The innermost binder of a name decides: the `with`'s type over a `plambda`'s effect.
(define lib (module
  (define-type t int)
  (define-type (f (a type)) (listof a acyclic))
  (define-effect e (read @h))))
(define o (with lib (module
  (define-syntax mk-t (syntax-rules ((_ x) (the t x))))
  (define-syntax mk-f (syntax-rules ((_ x) (the (f int) (list x x)))))
  (define-syntax mk-e (syntax-rules ((_ x) ((the (subr e () int) (lambda () x)))))))))
(define over (lambda ((m (moduleof (abs u type) (val v u) (val w (-> (u) int)))))
  (with m (module (define-syntax get (syntax-rules ((_) (w (the u v)))))))))
(define mk (plambda ((t effect)) (lambda () (with lib (module
  (define-syntax g (syntax-rules ((_ x) (the t x)))))))))
(list (with o (mk-t 1)) (car (with o (mk-f 2))) (with o (mk-e 3))
      (let ((q (module (define-type u int) (define v 4) (define w (lambda ((x u)) x)))))
        (with (over q) (get)))
      (with ((proj mk pure)) (g 6)))
