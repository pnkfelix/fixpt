;;; The hidden operations written directly (`TODO.md` §358, §360): each takes the
;;; value made where it is checked as an ordinary operand, of its type, so that a
;;; program gives one only as a form makes it (`(identity-of T)`; a `datarep` the
;;; data forms alone make).
(define m (the (mapping int int @t) (make-mapping (identity-of int))))
(begin (mapping-set! m 3 4) (mapping-ref m 3 0))
(list ((proj %eqv? int) (identity-of int) 3 3) ((proj %eqv? int) (identity-of int) 3 4)
      (%eqv? (identity-of string) "ab" (string-append "a" "b"))
      ((proj %eqv? (listof int acyclic)) (identity-of (listof int acyclic)) (list 1 2) (list 1 2)))
(tagcase (data->bytes (listof int acyclic) (list 7 8))
  (data b (tagcase (bytes->data (listof int acyclic) b) (data v v) (else y nil)))
  (else y nil))
