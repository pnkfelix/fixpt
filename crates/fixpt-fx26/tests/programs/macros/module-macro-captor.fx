;; ! `k`, which an expansion here names as its macro has it, is bound inside a `module` around the use, where renaming it may change what the module gives: not yet
;; A `module`'s macro in its items, its template's `k` the module's, where a
;; binder nearer the use binds `k` (`TODO.md` §341, 5, C): renaming the
;; binder is refused inside a `module`, as for any macro.
(define m (module
  (define k int 10)
  (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))
  (define g (lambda ((k int)) (twice k)))))
(m::g 1)
