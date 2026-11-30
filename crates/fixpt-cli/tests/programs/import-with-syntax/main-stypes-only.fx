;; Only the file's `swapped`: its signature still names the file's type.
(define st (load-module "stypes.fx"))
(import-with-syntax st (only swapped))
(swapped (x y))
