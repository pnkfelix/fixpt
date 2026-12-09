;; => 2
;; A use's binder may be a trailmark (TODO.md §341, 2), which it shadows
;; where it binds.
(define-syntax hi (trailmark))
(define-syntax let1 (syntax-rules ((_ x e body) (let ((x e)) body))))
(let1 hi 1 2)
