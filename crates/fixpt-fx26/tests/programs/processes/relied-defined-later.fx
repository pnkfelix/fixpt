;; ! `later` is read by a procedure that may cross into a process, so it must hold what may cross, and a (arrayof int @a) is not: a array at @a, which can be written
;; A cell's procedure reads a global not yet defined: relied on to hold
;; what may cross when it is, and refused at its definition when it does
;; not (the user's, 2026-12-02: the check deferred to the end of the
;; definitions that form the cycle, as `run/icells.fx`'s knot is).
(define-type getter (subr (maxeff (read (globals later)) spin) () int))
(define cell (icell getter @k) (make-icell))
(define later (arrayof int @a) (make-array 1 0))
