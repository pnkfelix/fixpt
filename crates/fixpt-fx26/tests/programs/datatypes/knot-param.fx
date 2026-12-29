; Rejected: a knot by what the group's type is given, kept by the other.
(define-datatypes #:generative
  ((one (a type)) (a (two a)))
  ((two (a type)) (b (ref a @c)) (c (one a))))
(define-type t (subr pure ((one (subr (read @c) () int))) int))
