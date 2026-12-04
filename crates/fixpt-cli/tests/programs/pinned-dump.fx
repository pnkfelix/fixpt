;; A global's pinned bytevector (TODO.md §336), through a heap dump: the
;; dump copies it as an ordinary bytevector, its bytes the same.
(define buf (bytevectorof @t) (make-pinned-bytevector 100000 (int->u8 5)))
(bytevector-u8-set! buf 99999 (int->u8 7))
(define main (subr (maxeff spin (read @globals) (read @t) (write @t)) () int)
  (lambda ()
    (begin (bytevector-u8-set! buf 1 (int->u8 9))
           (+ (bytevector-u8-ref buf 0)
              (+ (bytevector-u8-ref buf 1) (bytevector-u8-ref buf 99999))))))
