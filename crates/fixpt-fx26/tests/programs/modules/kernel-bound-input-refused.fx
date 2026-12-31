;; ! not a subroutine: int
;; A `load-input` file's parameter `or`, an `int`, at a list's head: a call
;; of it, refused, as in a program (`TODO.md` §341, 1; Kayak's request,
;; 2026-12-21); it was the form, and this gave `#t`.
((load-input "../module-files/kernel-bound-or.fx") 1)
