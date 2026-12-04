;; A module file given `effect-param-core.fx` as a parameter, unqualified:
;; its effect `ef` given a type's parameter and a `proj`'s
;; (`modules/effect-through-parameter.fx`).
(module-parameters ((m (load-moduleof "effect-param-core.fx") #:unqualified)))
(hide (define k (load-module "effect-param-holder.fx")) (import k (type holder) hold))
(define h (the (holder ef) (product (#:f inc))))
(define h2 (holder ef) ((proj hold ef) inc))
(define* both (subr ef (int) int) (lambda (x) ((extract h2 #:f) ((extract h #:f) x))))
