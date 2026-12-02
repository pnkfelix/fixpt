;; Each atom with text, written as every machine writes it, the evaluator
;; too: a string's escapes and a character's names; a symbol between bars
;; where it would not read back bare, a string's escapes inside them, as
;; R7RS reads `|…|` (Heist's names with spaces, 2026-12-02).
(define s string "a\"b\\c\nd\te\x1;")
(the (listof datum acyclic)
     (list s (string->symbol s) '|hey look| '|x\x41;y| '|1| '|| 'plain
           #\space #\x1 #\" #:|k w| (string->utf8 "q\"r")))
