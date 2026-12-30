; Refused
;;; A procedure that writes nothing, but may return again (`(comefrom @k)`):
;;; by then others may have written `c`.
(define c (ref int @c) (new 0))
(define again
  (subr (maxeff (read @c) (read (globals c)) (comefrom @k)) () int (ensures r (<= 0 (get c))))
  (lambda () 0))
