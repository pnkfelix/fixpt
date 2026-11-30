;;; Tables keyed by structure (`TODO.md` §317): each key made again to be
;;; found, with garbage made between, so that collections move what a hash
;;; holds: a product's ref, compared by identity and hashed by its address,
;;; rehashed after each; and strings, hashed by their contents, never.
(define-type slot (productof (#:n int) (#:cell (ref int @k))))
(define-type slots (mapping slot int @t))
(define-type names (mapping string int @t))
(define-effect uses (maxeff (read @t) (write @t) (alloc @t) (read @k) (write @k) (alloc @k) spin))
(define* fill! (subr (maxeff uses) (slots names (ref int @k) int int) unit)
  (lambda (t u r i n)
    (if (= i n)
        #u
        (begin (mapping-set! t (product (#:n (modulo i 50)) (#:cell r)) i)
               (mapping-set! u (int->string i) i)
               (fill! t u r (+ i 1) n)))))
;; The sum of what each key made again finds, for keys `i` on.
(define* total (subr (maxeff uses) (slots names (ref int @k) int int int) int)
  (lambda (t u r i n acc)
    (if (= i n)
        acc
        (let ((junk (the (arrayof int @k) (make-array 64 i))))
          (total t u r (+ i 1) n
                 (+ acc (+ (mapping-ref t (product (#:n (modulo i 50)) (#:cell r)) 0)
                           (mapping-ref u (int->string (array-ref junk 63)) 0))))))))
(define* eqtable-keys (subr (maxeff uses (alloc @heap)) (int) (listof string @heap))
  (lambda (n)
    (let ((t (the slots (make-mapping (identity-of slot))))
          (u (the names (make-mapping (identity-of string))))
          (r (the (ref int @k) (new 0))))
      (begin (fill! t u r 0 n)
             (list (int->string (mapping-count t)) (int->string (mapping-count u))
                   (int->string (total t u r 0 n 0)))))))
(eqtable-keys 20000)
