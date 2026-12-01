;;; A walk's key read before its first step (`TODO.md` §324): each machine
;;; says it is at no entry, and stops.
(define m (the (mapping int int @t) (make-mapping (identity-of int))))
(begin (mapping-set! m 1 10) 'filled)
(letregion g (mapping-walk-key (the (mapping-walk int int @t g) (mapping-walk m))))
'unreached
