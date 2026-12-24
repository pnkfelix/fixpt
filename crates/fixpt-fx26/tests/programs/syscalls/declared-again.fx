;;; A runtime's own code keeps its syscalls' names apart: a name declared
;;; again alike is as before; at another host name or type, the second
;;; declaration fails as it runs, saying the first.
(define-optional-syscall page-words "code:page-words/1" (subr (io sys) () int))
(define-optional-syscall page-words "code:page-words/1" (subr (io sys) () int))
(syscall-available? page-words)
(define-optional-syscall page-words "test:page-words/2" (subr (io sys) () int))
