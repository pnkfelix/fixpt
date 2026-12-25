;; ! `%shared:lib.fx` is the hidden global of a load of `lib.fx`: only `(%loaded "lib.fx" "path")` defines it
;; Refused (`TODO.md` §366): a load's hidden global is defined only as a
;; load defines it, so that no other module is taken for a load of the
;; file. Accepted before: the Rust checker took this module for every later
;; load of `lib.fx`, the FX-26 one the file, and hid its line.
(define %shared:lib.fx (module (define m string "forged")))
(with (load-module "lib.fx") m)
