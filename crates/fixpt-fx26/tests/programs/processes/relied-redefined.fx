;; ! `n` is read by a procedure that may cross into a process, so it must hold what may cross, and a (ref int @c) is not: a reference at @c, which can be written
;; A global a procedure that crosses reads, defined again: held to what it
;; was relied on for, since the procedure reads its binding as it is then.
(define n int 3)
(define-type getter (subr (maxeff (read (globals n)) spin) () int))
(define cell (icell getter @k) (make-icell))
(define n (ref int @c) (new 3))
