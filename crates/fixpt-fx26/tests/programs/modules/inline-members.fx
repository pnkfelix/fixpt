;; => (252500 377250 42 0 5 7 10 9)
;; A module file's small members, imported into a program through a name
;; for its load, inlined where the program calls them (`TODO.md` §326,
;; stage 2), from its source or its `.fasl`; and one defined again, which
;; the calls then see.
(define lib (load-module "../module-files/inline-members.fx"))
(define m lib)
(import m lit-var lit-neg lit-negative? twice pick greet flip adder)
(define run (subr (maxeff spin (read @globals)) (int int int) int)
  (lambda (i l acc)
    (if (= i 1000)
        acc
        (run (+ i 1) (lit-neg (+ l 2)) (+ acc (if (lit-negative? l) (lit-var l) 1))))))
(define before (run 0 8 0))
(define lit-neg (subr pure (int) int) (lambda (l) (+ l 1)))
(list before (run 0 8 0) (twice 21) (pick -5) (pick 5) (flip 6) (string-length (greet))
      ((adder 4) 5))
