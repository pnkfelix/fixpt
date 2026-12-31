;; => 7
;; A use's binder bound, or a value it names, in a description the template
;; writes: placed by the scopes of the kernel's forms of descriptions
;; (`description-forms`), a `poly`'s, a `mu`'s, a `dletrec`'s, a procedure
;; type's named parameter and specification, a `globals`' name.
(define-syntax id-type
  (macro (_ dvar) desc)
  (syntax-rules ((_ d) (poly ((d type)) (subr pure (d) d)))))
(define-syntax rec-list
  (macro (_ dvar desc) desc)
  (syntax-rules ((_ l e) (mu l (oneof e (oneof nil (pairof l l @t)))))))
(define-syntax pairs
  (macro (_ dvar desc) desc)
  (syntax-rules ((_ a e) (dletrec ((a (oneof e (pairof a a @t)))) a))))
(define-syntax positive-arrow
  (macro (_ bvar desc) desc)
  (syntax-rules ((_ x t) (-> ((x : t)) t (requires (< 0 x))))))
(define-syntax reads
  (macro (_ id) desc)
  (syntax-rules ((_ g) (subr (read (globals g)) () int))))
(define base int 4)
(define f (id-type a) (plambda ((a type)) (lambda (x) x)))
(define ns (rec-list l int) 1)
(define inc (positive-arrow n int) (lambda (n) (+ n 1)))
(define get-base (reads base) (lambda () base))
(define ps (pairs a int) 1)
(+ ((proj f int) (get-base)) (inc 2))
