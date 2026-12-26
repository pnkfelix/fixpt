;; => ("forged" "forged too" "loaded")
;; A program's names spelled as a load's hidden global was, `%shared:key`,
;; or as the front end's is, `|§shared:key|` (`TODO.md` §366): its own,
;; held apart from the front end's `§shared:key`, so a later load of the
;; file is the file's module. Refused before, by a rule on the spelling;
;; and before that, the Rust checker took such a module for every later
;; load of the file, the FX-26 one the file.
(define |§shared:fx26:convention-types.fx| (module (define m string "forged")))
(define %shared:fx26:convention-types.fx (module (define m string "forged too")))
(define cvt (load-module "fx26:convention-types.fx"))
(define-type ints (select cvt cv-ints))
(list (with |§shared:fx26:convention-types.fx| m) (with %shared:fx26:convention-types.fx m)
      (if (= (length (the ints (list 1 2))) 2) "loaded" "?"))
