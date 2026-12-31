;; Types of a program's named as a `.fasl`'s routes were and as the front
;; end's are (`fasl.rs`'s `a_fasls_routes_are_apart_from_a_programs_type_names`).
(define-generative |§fasl-dep:0| int #:seal up #:unseal down)
(define-generative %fasl-dep:0 int #:seal up2 #:unseal down2)
(define five |§fasl-dep:0| (up 5))
(define seven %fasl-dep:0 (up2 7))
(define one (subr pure (|§fasl-dep:0|) int) (lambda (x) (down x)))
(define two (subr pure (%fasl-dep:0) int) (lambda (x) (down2 x)))
