;; ! `k`, which a macro of a `module` names, where the module an expression makes is opened, within a `with` of another expression: not yet, bind the inner module to a name and open that
;; A `module`'s macro used where its module is opened by an expression no name holds, within a
;; `with` of another expression (`TODO.md` §341, C's rest): `#%opened`, which the template reaches
;; the module by, would name the inner one; not yet.
(define mk (lambda ((a int))
  (module (define k int a) (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k))))))))
(define mk2 (lambda ((a int)) (module (define j int a))))
(with (mk 3) (with (mk2 4) (twice j)))
