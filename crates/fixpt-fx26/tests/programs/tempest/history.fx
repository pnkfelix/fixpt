; Accepted: every deposit is recorded, for tests alone: `fixpt test` checks
; the stash against them, and a build keeps no history (`docs/fx26.md`,
; "Code only tests run").
(define stash (ref int @s) (new 0))
(define deposits (ref (listof int acyclic) @tempest) (new nil))
(define sum (subr pure ((listof int acyclic)) int)
  (lambda (xs)
    (letrec ((go (subr pure ((listof int acyclic)) int)
               (lambda (ys) (if (null? ys) 0 (+ (car ys) (go (cdr ys)))))))
      (go xs))))
(define* deposit!
  (subr (maxeff (read @s) (write @s) (read @tempest) (write @tempest)) (int) unit)
  (lambda (n)
    (begin
      (set stash (+ (get stash) n))
      (tempest (set deposits (cons n (get deposits)))
               (assert (= (get stash) (sum (get deposits))))))))
(begin (deposit! 3) (deposit! 4) (get stash))
