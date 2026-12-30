; Verified
;;; `(old e)` in an `ensures`, `e` as it was on entry: of a global's cell, and
;;; through calls, each `ensures` of what is so after it.
(define stash (ref int @stash) (new 0))
(define put
  (subr (maxeff (read @stash) (write @stash) (read (globals stash))) ((n : int)) int
        (requires (<= 0 (get stash)))
        (ensures r (and (= (new (get stash)) (+ (old (get stash)) n)) (= r (old (get stash))))))
  (lambda (n) (let ((was (get stash))) (begin (set stash (+ was n)) was))))
(define twice
  (subr (maxeff (read @stash) (write @stash) (read (globals stash put))) ((n : int)) unit
        (requires (and (<= 0 n) (<= 0 (get stash))))
        (ensures r (= (new (get stash)) (old (+ (get stash) (* 2 n))))))
  (lambda (n) (begin (put n) (put n) #u)))
(begin (set stash 0) (twice 4))
