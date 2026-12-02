;; ! a process may share nothing that can be written, and its body holds `len`: a procedure that has (read @globals)
;; Reading `@globals`, any global's binding, says none in particular, so it
;; may be one no process may hold: a procedure that may is not
;; transmissible (the user's, 2026-12-02).
(define n int 3)
(define* len (subr (maxeff (read @globals) spin) () int) (lambda () n))
(define out (icell int @r) (make-icell))
(define w (addr int @w) (spawn (box int p) (icell-put! out (+ (receive box) (len)))))
(begin (send w 10) (icell-get out))
