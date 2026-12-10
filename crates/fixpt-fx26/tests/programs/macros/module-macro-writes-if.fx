;; ! `if` is written by `pick`'s template, where it is the kernel's `if`: a macro of that name would change what `pick` makes
;; A top-level `module`'s macro whose template writes `if`, the kernel's
;; there: a macro named `if` defined after would change what it makes,
;; refused as for a top-level macro's (`TODO.md` §341, 2 and 5, C).
(define m (module (define k int 10) (define-syntax pick (syntax-rules ((_ e) (if e k 0))))))
(define-syntax if (syntax-rules ((_ a b c) 0)))
0
