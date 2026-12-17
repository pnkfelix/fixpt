;;; The calls given a description (`TODO.md` §358), written with `proj`: each
;;; noted at the call, as the forms' are, and given it by the compilers; and
;;; `(identity-of T)`, a value made where it is checked (§360).
(define m (the (mapping int int @t) (make-mapping (identity-of int))))
(begin (mapping-set! m 3 4) (mapping-ref m 3 0))
(list ((proj %eqv? int) 3 3) ((proj %eqv? int) 3 4) (%eqv? "ab" (string-append "a" "b"))
      ((proj %eqv? (listof int acyclic)) (list 1 2) (list 1 2)))
(tagcase ((proj %data->bytes (listof int acyclic)) (list 7 8))
  (data b (tagcase ((proj %bytes->data (listof int acyclic)) b) (data v v) (else y nil)))
  (else y nil))
