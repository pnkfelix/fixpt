;;; A lookup only reads its mapping (`TODO.md` §324): so in an `attempt`, and
;;; behind a procedure that only reads; with no keys' region to make up.
(define ages (the (mapping string int @t) (make-mapping (identity-of string))))
(mapping-set! ages "ada" 36)
(define age (subr (maxeff spin (read @t) (read @globals)) (string) int)
  (lambda (name) (mapping-ref ages name -1)))
(list (age "ada") (attempt (age "ada") (lambda ((why string)) -99))
      (attempt (if (mapping-has? ages "bob") 1 0) (lambda ((why string)) -99)))
