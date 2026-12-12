;; A definition that fails as it runs, and uses of its name after (`TODO.md`
;; §349): refused, `x` broken until defined again. Run whole, the run
;; stops at the failure; at the REPL, each use says so.
(define-type c (bloblet (fields int) @heap))
(define x c (if (= 1 (+ 0 1)) (error "no x") (make-bloblet 0 5)))
(bloblet-ref x 0)
(bloblet-set! x 0 7)
(define x c (make-bloblet 0 9))
(bloblet-ref x 0)
