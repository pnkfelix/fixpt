;; ! a failure relayed, and no worker to take it
;; A task adopted as a monitored process's (kayak's
;; docs/requests/fixpt-sched-monitored.md) that fails: its group's handler
;; on this worker hands the failure to the runtime, to be taken where the
;; process was spawned. Fixpt's runtime places nothing, so a relay is a
;; fault: an error, not a failure dropped.
(define p (load-module "fx26:processes.fx"))
((with p %adopt) (lambda () (error "the process failed")) #t)
((with p %turn))
