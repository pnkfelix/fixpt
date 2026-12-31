;; Unit is a value of its own at run time, on every machine (`TODO.md` §371):
;; not a symbol, written or made by a primitive (`set`'s), and a shape of its
;; own, `unit?`, which `typecase` tells from a symbol. Before, the literal
;; `#u` was the symbol `#u` and `set`'s unit the heap's own value, and unit
;; had the symbol's shape: `(symbol? #u)` was `#t`.
(define r (ref int @heap) (new 0))
(define made unit (set r 1))
(define f (subr pure ((oneof symbol unit)) int)
  (lambda (x) (typecase x (unit u 1) (else s 2))))
(define n (subr pure (bool) int) (lambda (b) (if b 1 0)))
(list (n (symbol? #u)) (n (symbol? made)) (n (unit? #u)) (n (unit? made)) (n (unit? 'a))
      (f #u) (f made) (f 'a))
