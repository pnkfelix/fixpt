;; => 3
;; What a runtime with workers calls (kayak's
;; docs/requests/fixpt-sched-workers.md): each task a spawn placed is
;; adopted, forked here and run by nothing yet, the second as a monitored
;; process's, which does not fail; a turn runs them. Fixpt's
;; runtime places none, so only a program that loads the scheduler calls
;; them.
(define p (load-module "fx26:processes.fx"))
(define n (ref int @sched) (new 0))
(define before int
  (let ((r n))
    (begin
      ((with p %adopt) (lambda () (set r (+ (get r) 1))) #f)
      ((with p %adopt) (lambda () (set r (+ (get r) 2))) #t)
      (get r))))
((with p %turn))
(+ before (get n))
