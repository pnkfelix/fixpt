;;; Operations once forms, standard procedures now (`TODO.md` §341, 3; the
;;; user's, 2026-12-10: "Why wouldn't you convert them to standard
;;; procedures if you can?"): `icell-get`, `icell-put!` and the other
;;; scheduler's operations, members of its load, and `mapping-update!`, of
;;; `fx26:prelude.fx`'s, each the value of its name where nothing binds
;;; it: called, given as a value, and shadowed.
(define c (icell int @o) (make-icell))
(define put (subr (init @o) ((icell int @o) int) unit) (proj (proj icell-put! @o) int))
(define m (mapping int int @m) (make-mapping (identity-of int)))
(define bump (subr (maxeff (read @m) (write @m) (alloc @m))
                   ((mapping int int @m) int (subr pure (int) int) int) unit)
  (proj (proj (proj mapping-update! @m) int int) pure))
(put c 6)
(bump m 1 (lambda ((x int)) (+ x 10)) 5)
(mapping-update! m 1 (lambda ((x int)) (* x 2)) 0)
(list (icell-get c) (mapping-ref m 1 0)
      (let ((self 3) (send (lambda ((a int) (b int)) (- a b)))) (send self 1))
      (let ((mapping-update! (lambda ((n int)) (+ n 1)))) (mapping-update! 41)))
