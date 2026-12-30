; Unverified
;;; A stash and a ghost history of what was put in it: their sums agree, so
;;; long as every deposit is kept. No build has the history. With a solver,
;;; every word verifies.
(define-type ints (listof int acyclic))
(define-generative log ints #:seal up #:unseal down)
(define stash (ref int @s) (new 0))
(define deposits (ref log @ghost) (new (up nil)))
(define total
  (subr (read (globals down)) ((p : log)) int)
  (letrec ((sum (subr pure (ints) int)
                (lambda (xs) (if (null? xs) 0 (+ (car xs) (sum (cdr xs)))))))
    (lambda (p) (sum (down p)))))
(define deposit!
  (subr (maxeff (read @s) (write @s) (read @ghost) (write @ghost)
                (read (globals stash deposits up down))) ((n : int)) unit
        (requires (= (get stash) (total (get deposits))))
        (ensures r
                 (and (= (new (get stash)) (new (total (get deposits))))
                      (= (new (get stash)) (+ (old (get stash)) n)))))
  (lambda (n)
    (begin
      (set stash (+ (get stash) n))
      (ghost (set deposits (up (cons n (down (get deposits)))))))))
