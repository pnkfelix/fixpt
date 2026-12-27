;;; A module file's macro naming its `¤k` (`loads/held.fx`), imported: the
;;; name the expander says the module gives is the file's (`TODO.md`
;;; §366). Before, the FX-26 checker took it to be `¤k`, its shown name
;;; held again, and refused `v`, against the Rust checker.
(define kit (load-module "loads/held.fx"))
(import-with-syntax kit (only getk))
(define v int (getk))
