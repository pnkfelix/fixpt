;; ! `p`: a `module`'s procedural macro, not yet
;; A procedural macro among a `module`'s items (`TODO.md` §341, 5, C): not
;; yet, its `rename` to be held to what the module shows first.
(define m (module (define-syntax p (er-macro-transformer (lambda (f r c) 1)))))
1
