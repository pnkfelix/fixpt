;; => 13
;; A procedure that reads globals that hold what may cross may cross too:
;; here an int, and a procedure that reads it.
(define n int 3)
(define* get-n (subr (read (globals n)) () int) (lambda () n))
(define* len (subr (read (globals get-n n)) () int) (lambda () (get-n)))
(define out (icell int @r) (make-icell))
(define w (addr int @w) (spawn (box int p) (icell-put! out (+ (receive box) (len)))))
(begin (send w 10) (icell-get out))
