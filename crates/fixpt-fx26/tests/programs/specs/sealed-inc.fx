; Unverified
;;; A sealed type's own implementation proved: `count`, an abstraction
;;; function, reads only its conversion's global, so a specification may
;;; call it, and the solver, given its definition, sees through the seal.
;;; With one, every word verifies; the verifier's own prover leaves `inc`'s
;;; `ensures` open.
(define-generative tally int #:seal up #:unseal down)
(define count (subr (read (globals down)) ((c : tally)) int) (lambda (c) (down c)))
(define inc (subr (read (globals up down)) ((c : tally)) tally
              (ensures r (= (count r) (+ (count c) 1))))
  (lambda (c) (up (+ (down c) 1))))
(count (inc (up 4)))
