(define-type c (bloblet (fields int) @heap))
(define x c (make-bloblet 0 5))
(define y int (begin x 6))
(define x string (if (= 1 (+ 0 1)) (error "no x") "s"))
(string-length x)
y
(define x c (make-bloblet 0 9))
(bloblet-ref x 0)
y
