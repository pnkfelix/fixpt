;; => (116 122 22 1 8 30 30 5 4)
;; A `module`'s macro's template naming what the module hides or what is bound around it (`TODO.md`
;; §341, C's rest, step 3): where the module is opened, through its frame, `(with (with P
;; %frame:…) x)`, a shown item of the values its macros' text so names, made with the module,
;; each `P`'s own (`i`'s `a` and `h`, `j`'s); a binder at the use of `P`'s first name renamed. In
;; its items, what the name means where the macro is defined: the item, though a parameter around
;; the module has its name (`mk2`), or the parameter (`mk3`). An item of a module around it
;; (`o`'s `c`); a hidden abstract type, which the module's type keeps unnamed, `(abs %hidden:t
;; type)`, its values passed between its macros (`m`).
(define mk (lambda ((a int))
  (module
    (hide (define h int (* a 2)))
    (define k int 1)
    (define-syntax sum (syntax-rules ((_ e) (+ (+ e k) (+ h a))))))))
(define i (mk 5))
(define j (mk 7))
(define mk2 (lambda ((k int))
  (module (define k int 1) (define-syntax g (syntax-rules ((_) k))) (define z int (g)))))
(define mk3 (lambda ((a int))
  (module (define-syntax geta (syntax-rules ((_) a))) (define z int (geta)))))
(define o (module
  (define c int 30)
  (define n (module (define-syntax getc (syntax-rules ((_) c)))))))
(define m (module
  (hide (define-generative t int #:seal up #:unseal down)
        (define z t (up 4))
        (define bump (subr pure (t) t) (lambda ((x t)) (up (+ (down x) 1))))
        (define peek (subr pure (t) int) (lambda ((x t)) (down x))))
  (define-syntax getz (syntax-rules ((_) z)))
  (define-syntax bumped (syntax-rules ((_ e) (bump e))))
  (define-syntax peeked (syntax-rules ((_ e) (peek e))))))
(list (with i (sum 100)) (with j (sum 100)) (let ((h 0) (i j)) (with i (sum 0)))
      (let ((x (mk2 3))) (with x z)) (let ((x (mk3 4))) (with x (+ z (geta))))
      (with (with o n) (getc)) (with o (with n (getc)))
      (with m (peeked (bumped (getz)))) (let ((p m)) (with p (peeked (getz)))))
