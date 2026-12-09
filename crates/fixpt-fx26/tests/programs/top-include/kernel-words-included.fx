;; => (3 15)
;; A name an `include` brings shadows the kernel's form for the forms after
;; it (`TODO.md` §341, 2; the user's, 2026-12-09), as a definition does:
;; `kernel-words.fx` gives `send`, so `(send 1 2)` is a call.
(define words ((load-module "../module-files/kernel-words.fx")))
(include words)
(list (send 1 2) (twice 7))
