;; => (252500 7)
;; A module file's members called by another module file that imports
;; them (`TODO.md` §326, stage 2 in a module file), inlined there behind
;; a guard (`programs/module-files/import-members.fx`).
(define m (load-module "../module-files/import-members.fx"))
(import m run flipped)
(list (run 0 8 0) (flipped 6))
