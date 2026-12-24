;;; Whether a syscall is there is asked of the runtime's own table, which
;;; only a declaration's run writes (`docs/research/syscalls.md`, "The
;;; runtime's table"): no name the program defines or binds answers for it
;;; (`TODO.md` §366), a name never declared is not there, and one defined
;;; again after its declaration is still the runtime's.
(define-optional-syscall frob "test:frob/1" (subr (io sys) (int) int))
(define %syscall-available:frob bool #t)
(syscall-available? frob)
(let ((%syscall-declared? (lambda ((n string)) #t))) (syscall-available? frob))
(syscall-available? undeclared)
(define-optional-syscall page-words "code:page-words/1" (subr (io sys) () int))
(define page-words int 5)
(syscall-available? page-words)
