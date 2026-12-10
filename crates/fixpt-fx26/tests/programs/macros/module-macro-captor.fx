;; ! `k`, which an expansion here names as its macro has it, is an item of a `module` around the use, whose name is what the module gives, which renaming would change: not yet
;; A `module`'s macro in its items, its template's `k` the module's, where
;; an item of a `module` inside it binds `k` around the use (`TODO.md`
;; §341, 5, C): renaming that binder would change what that module gives,
;; so it is refused; a lambda's or a `let`'s is renamed
;; (`modules/module-gives-marks.fx`).
(define m (module
  (define k int 10)
  (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))
  (define n (module (define k int 2) (define z int (twice 1))))))
(with m (with n z))
