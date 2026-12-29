;; => 3
;; A macro among a module's items that names a group's types and
;; constructors (`TODO.md` §374), used outside it; and macros used in a
;; group's program, beside a constructor's name bound nearer.
(define m
  (module
    (define-datatypes #:generative
      ((tree (a type)) (leaf a) (node (forest a)))
      ((forest (a type)) (fnil) (fcons (tree a) (forest a))))
    (define-datatype metres #:generative #:seal to-m #:unseal of-m (m-tag int))
    (define-syntax twig (macro (_ expr) expr)
      (syntax-rules ((_ x) (the (tree int) (node (fcons (leaf x) (fnil)))))))
    (define-syntax far (macro (_ expr) expr) (syntax-rules ((_ x) (the metres (m-tag x)))))))
(define twigs ((select m tree) int) (with m (twig 3)))
(define away (select m metres) (with m (far 5)))
(define-datatype shape #:generative #:unseal shape-of (circle int) (dot))
(define-syntax round (macro (_ expr) expr) (syntax-rules ((_ x) (circle x))))
(define s shape (let ((circle 3)) (round circle)))
(tagcase s (circle (r) r) (dot () 0))
