;; ! a process may share nothing that can be written, and its body holds `len`: a procedure that has (read (globals arr))
;; A procedure that reads a global no process may hold may not cross into
;; one either, however little it does with it (kayak's
;; docs/requests/fixpt-icell-sendable.md, question 3; the user's,
;; 2026-12-02): here only an array's length, which a worker of another heap
;; would still read from the heap the array is in.
(define arr (arrayof int @a) (make-array 3 0))
(define* len (subr (maxeff (read (globals arr)) spin) () int) (lambda () (array-length arr)))
(define out (icell int @r) (make-icell))
(define w (addr int @w) (spawn (box int p) (icell-put! out (+ (receive box) (len)))))
(begin (send w 10) (icell-get out))
