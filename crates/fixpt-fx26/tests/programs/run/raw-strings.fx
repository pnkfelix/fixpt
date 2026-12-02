;; Raw strings (Rust's design, the user's, 2026-12-02): the text as written,
;; no escape in it, closed by `"` and as many `#` as opened with; a string,
;; or with `#utf8r`, UTF-8 text.
(define a string #r"C:\path\n")
(define b string #r#"say "hi" (no escapes)"#)
(define c string #r##"a "# inside"##)
(define d string #r"two
lines")
(define u utf8 #utf8r##"a "# raw \n"##)
(the (listof datum acyclic)
     (list (string=? a "C:\\path\\n") (string=? b "say \"hi\" (no escapes)")
           (string=? c "a \"# inside") (string=? d "two\nlines") #r"" c
           (utf8=? u #utf8"a \"# raw \\n") u))
