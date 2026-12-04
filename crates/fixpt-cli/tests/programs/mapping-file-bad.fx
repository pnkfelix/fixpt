;; A mapping's file (TODO.md §337, 5) whose entries were written over after
;; it was made, the argument: mapped (its header is whole), then a key
;; looked up, which reads an entry found malformed and fails the run, said.
(define-datatype place (at string int))
(define-datatype item (atom symbol place) (num i64 place) (group (listof item acyclic) place))
(define main (subr (maxeff spin (io args) (io fs-read) (alloc @t) (read @t)) () int)
  (lambda ()
    (tagcase (mmap-mapping-file string item (car (the (listof string @t) (args))))
      (data f (if (mapping-has? f "k17") 1 2))
      (bad k 3)
      (full u 5)
      (failed e 4))))
