;;; What a dump keeps, written after a resume (Heist's
;;; `fixpt-mapping-in-dump.md`): a mapping by identity, empty when dumped,
;;; whose index is a bytevector; a bytevector and a string at a region.
;;; Each was put in the image's half mapped read-only. 0 if each reads back.
(define-type slots (arrayof int @r))
(define a slots (make-array 1 7))
(define t (the (mapping slots string @r) (make-mapping (identity-of slots))))
(define b (the (bytevectorof @r) (make-bytevector 4 (int->u8 1))))
(define s (the (stringof @r) (make-string 4 #\a)))
(define main (subr (maxeff spin (read @globals) (read @r) (write @r) (alloc @r)) () int)
  (lambda ()
    (begin
      (mapping-set! t a "found")
      (bytevector-u8-set! b 0 (int->u8 9))
      (string-set! s 0 #\z)
      (+ (if (string=? (mapping-ref t a "missing") "found") 0 1)
         (+ (if (= (u8->int (bytevector-u8-ref b 0)) 9) 0 2)
            (if (char=? (string-ref s 0) #\z) 0 4))))))
