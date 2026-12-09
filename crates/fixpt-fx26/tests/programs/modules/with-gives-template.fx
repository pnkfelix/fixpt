;; => (1001 2 3 10)
;; A module bound by a `let`, its shape its value's (`TODO.md` §341, 5):
;; `m`'s `twice` and `if` in its body; the macro `twice` outside; a
;; template's `if` the kernel's wherever the macro is used, by hygiene.
(define-syntax twice (macro (_ expr) expr) (syntax-rules ((_ e) (if #t (* e 2) 0))))
(define-syntax tw (macro (_ expr) expr) (syntax-rules ((_ e) (if #t (* e 2) 0))))
(define lib ((load-module "../module-files/with-gives-lib.fx")))
(let ((m lib)) (list (with m (twice 1)) (twice 1) (with m (if 1 1 1)) (with lib (tw 5))))
