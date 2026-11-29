;; => ((a b c) (1 2) ("x" #\y #t 2.5 #:k) ((op . 3) ((unquote 2 x) . 3)) (#u8(1) #utf8"é"))
;; Syntax types for literals, one of each of the reader's kinds (`TODO.md`
;; §319): a use writes the kind its signature says, and a template places
;; one as data, under `quote`. No two kinds overlap, nor any with `()`, a
;; list or a trailmark, so a `oneof` holds them beside those.
(define-syntax syms (macro/addressed ((symbol ...)) expr)
  (syntax-rules ((_ (s ...)) (list 's ...))))
(define-syntax ints (macro/addressed ((integer ...)) expr)
  (syntax-rules ((_ (i ...)) (list 'i ...))))
(define-syntax each
  (macro/addressed (string char boolean real keyword) expr)
  (syntax-rules ((_ s c b x k) (list (quote s) (quote c) (quote b) (quote x) (quote k)))))
(define-syntax unquote (trailmark))
(define-syntax pats
  (macro/addressed ((mu p (oneof () symbol integer (trailmark unquote) (p . p))) ...) expr)
  (syntax-rules #:trailmarks (unquote) ((_ q ...) (list (cons 'q 3) ...))))
(define-syntax blobs (macro/addressed (bytevector utf8) expr)
  (syntax-rules ((_ b u) (list 'b 'u))))
(define-syntax datums (macro (_ expr ...) expr)
  (syntax-rules ((_ e ...) (list (the datum e) ...))))
(datums (syms (a b c)) (ints (1 2)) (each "x" #\y #t 2.5 #:k) (pats op (unquote 2 x))
        (blobs #u8(1) #utf8"é"))
