;; => 7
;; A module's `define*`, used as a value by another of its items as the
;; module is made: at its type as written (Heist's, 2026-10-28), here kept
;; in a list of hooks that wants it so: at a region no hook reads, or a hook
;; could reach itself (`docs/research/hidden-loops.md`, §3).
(define m (module (define-type cmd (subr (maxeff (read @globals) (read @heap)) () int))
                  (define hook (ref (listof (subr pure (int) cmd) acyclic) @hooks) (new nil))))
(define mk (lambda ()
             (module (hide (include m))
                     (define* f (subr pure (int) cmd) (lambda (k) (lambda () k)))
                     (define r unit (set hook (list f))))))
(define made (mk))
(((car (get (with m hook))) 7))
