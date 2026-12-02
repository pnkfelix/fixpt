;;; A module file importing another's small members and calling them in a
;;; loop (`TODO.md` §326, stage 2 in a module file): each call inlined
;;; behind a guard on the global holding the other's module, a fast
;;; version's at the loop's start; `flip`, which names another member, is
;;; called.
(hide (define lib (load-module "inline-members.fx")))
(hide (import lib lit-var lit-neg lit-negative? flip))
(define run (subr (maxeff spin (read @globals)) (int int int) int)
  (lambda (i l acc)
    (if (= i 1000)
        acc
        (run (+ i 1) (lit-neg (+ l 2)) (+ acc (if (lit-negative? l) (lit-var l) 1))))))
(define flipped (subr (maxeff spin (read @globals)) (int) int) (lambda (n) (flip n)))
