;; => (3 3 3 116 7)
;; `with` of a module an expression makes, not a name or a path (the user's, 2026-12-11): read as
;; a `let` of a name no program writes, `%opened:place`, around the `with` of it; its abstract
;; types its own, as a `let`'s binding's. A macro of the module reaches what it shows, and through
;; its frame what it hides, by that name; a `let` at the use does not capture it.
(define mk (lambda ((a int))
  (module (define-generative t int #:seal up #:unseal down) (define z t (up a))
          (define peek (subr pure (t) int) (lambda ((x t)) (down x))) (define k int a))))
(define mk2 (lambda ((a int))
  (module
    (hide (define h int (* a 2)))
    (define k int 1)
    (define-syntax sum (syntax-rules ((_ e) (+ (+ e k) (+ h a))))))))
(list (with (mk 3) k) (with (mk 3) (peek z)) (let ((m (mk 3))) (with m (peek z)))
      (with (mk2 5) (sum 100)) (let ((h 0) (k 0)) (with (mk2 2) (sum 0))))
