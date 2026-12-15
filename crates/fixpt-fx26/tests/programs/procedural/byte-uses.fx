;; => (3 2 5)
;; Uses holding a bytevector and a `utf8`, looked at in the transformer:
;; where the FX-26 expander runs it apart, by text (`syn-text`), written as
;; they read, `#u8(…)` and `#utf8"…"`. A string, not an `int`, if one is lost.
(define-syntax blen
  (er-macro-transformer
    (lambda (form rename compare)
      (let ((b (car (cdr form)))) (if (bytevector? b) (bytevector-length b) "lost")))))
(define-syntax ulen
  (er-macro-transformer
    (lambda (form rename compare)
      (let ((u (car (cdr form)))) (if (utf8? u) (utf8-length u) "lost")))))
(list (blen #u8(4 5 6)) (blen #u8"ab") (ulen #utf8"héllo"))
