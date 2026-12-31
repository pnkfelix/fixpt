(define u (load-module "user.fx"))
(define d (load-module "dep.fx"))
(+ ((with d one) (with u v)) ((with d two) (with u w)))
