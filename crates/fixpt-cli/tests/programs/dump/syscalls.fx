;;; A runtime's program (`--syscalls`) that declares a syscall: its dump
;;; keeps the runtime's table of syscalls declared, which the dump's roots
;;; reach and no global's name does, so that a resumed run asks it as the
;;; load left it (`docs/research/syscalls.md`, "The runtime's table").
(define-optional-syscall page-words "code:page-words/1" (subr (io sys) () int))
(define main (subr (maxeff (io stdout) (io sys)) () unit)
  (lambda () (display (syscall-available? page-words))))
