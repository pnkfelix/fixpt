; Verified
;;; A variant's invariant, owed where its constructor is called and known
;;; where a `tagcase` has found its tag, however deep the value is in others.
(define-datatype span #:generative
  (none)
  (from (lo : int) (hi : int) #:invariant (<= lo hi))
  (both (a : span) (b : span)))
(define width
  (subr spin ((s : span)) int (ensures r (<= 0 r)))
  (letrec ((go (subr spin ((s : span)) int (ensures r (<= 0 r)))
             (lambda (s)
               (tagcase s
                 (none () 0)
                 (from (lo hi) (- hi lo))
                 (both (a b) (+ (go a) (go b)))))))
    (lambda (s) (go s))))
(define wider
  (subr (read (globals from)) ((s : span)) span)
  (lambda (s) (tagcase s (from (lo hi) (from lo (+ hi 1))) (else y y))))
(width (both (wider (from 1 4)) (both (none) (from 2 2))))
