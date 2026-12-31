;;; The eager reader's characters, in FX-26: what each is to the reader, and
;;; a string's escapes. A module file of the reader's regions and no state,
;;; which only `eager-reader.fx` loads.

(module-parameters ((rs region) (re region) (rm region) (rc region)))
(hide (define reader-types ((proj (load-module "fx26:eager-reader-types.fx") rs re rm rc))))
(import reader-types (type chars))

(define char-string (->* (char) string) (lambda (c) (char->string c)))

(define delimiter? (->* (char) bool)
  (lambda (c) (or (char-whitespace? c) (char-in? c "()[]\";'`,"))))
;; Whether an atom starting so may be a number: only then is it parsed as one.
(define number-start? (->* (char) bool)
  (lambda (c) (or (char-numeric? c) (char-in? c "+-.#"))))

(define hex-digit? (->* (char) bool)
  (lambda (c) (or (char-numeric? c) (char-in? (char-downcase c) "abcdef"))))
;; Whether `s` is `a` or `b`.
(define either? (->* (string string string) bool)
  (lambda (s a b) (or (string=? s a) (string=? s b))))
;; A space or a tab.
(define blank? (->* (char) bool)
  (lambda (c) (or (char=? c #\space) (char=? c (integer->char 9)))))
;; What was listed, newest first, as a string.
(define acc->string (->* (chars) string)
  (lambda (acc) (list->string (the chars (reverse acc)))))
;; Whether `i` is a position in `text`.
(define in-text? (->* (int string) bool)
  (lambda (i text) (and (>= i 0) (< i (string-length text)))))

;; The character a string's escape `\e` stands for, as a code, or -1.
(define escape-code (->* (char) int)
  (lambda (e)
    (case e ((#\n) 10)
            ((#\t) 9)
            ((#\r) 13)
            ((#\a) 7)
            ((#\b) 8)
            ((#\0) 0)
            (else -1))))
