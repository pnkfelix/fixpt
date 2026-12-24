;; => 2
;; A template's own binder bound again is renamed in the witness, to a
;; name no own binder's parameter has: here `x`, then `x/f2` (a name of
;; its own), then `x` again, renamed `x/f2/f2`, not `x/f2`, which would
;; capture the reference to the second.
(define-syntax nest
  (macro (_) expr)
  (syntax-rules ((_) (let ((x 1)) (let ((x/f2 2)) (let ((x 3)) x/f2))))))
(nest)
