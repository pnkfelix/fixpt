;; => (42 9 5 0)
;; `flush` (`docs/fx26.md`, "When a write is seen"): in a process after
;; its write, in a `par` branch beside a write, in a `race` branch, in a
;; procedure whose effect says `flush`, and passed as a value, a standard
;; procedure. Under Fixpt's scheduler a write is seen once made, so each
;; does nothing.
(define answer (icell int @c) (make-icell))
(define doubler (addr int @p)
  (spawn (box int r) (begin (icell-put! answer (* 2 (receive box))) (flush))))
(send doubler 21)
(define flushed (subr (maxeff flush (await @c)) ((icell int @c)) int)
  (lambda (c) (begin (flush) (icell-get c))))
(define left (icell int @d) (make-icell))
(define later (subr flush () unit) flush)
(define never (icell int @d) (make-icell))
(define both int
  (par ((u (begin (icell-put! left 4) (flush) 0)) (v (begin (flush) 5)))
    (+ (+ u v) (icell-get left))))
(list (flushed answer) both (race (begin (flush) 5) (icell-get never)) (begin (later) 0))
