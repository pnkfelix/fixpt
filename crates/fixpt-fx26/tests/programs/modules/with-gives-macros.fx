;; => (12 6 10 1001 9 3 0 77)
;; A `with` of a load of a file brings its macros, by its shape (`TODO.md`
;; §341, 5, C): the file's own `if`; `twice` of its `plus-base`, whose
;; `base` is the file's 5, not this program's 1000; one inside another
;; macro's use; a binder nearer than the `with` shadowing the file's `if`;
;; a program's macro of a name the file gives, outside the `with`.
(define lib (load-module "../module-files/gives-macros.fx"))
(define base int 1000)
(define-syntax my-when (macro (_ expr expr) expr) (syntax-rules ((_ c e) (if c e 0))))
(define-syntax twice (macro (_ expr) expr) (syntax-rules ((_ e) 77)))
(list (with lib (twice (plus-base 1)))
      (with lib (if 1 2 3))
      (let ((b 1)) (with lib (plus-base base)))
      (+ base (my-when #t (with lib (if 0 0 1))))
      (with lib (clamped 100))
      (with lib (let ((if (lambda ((a int) (b int) (c int)) c))) (if 1 2 3)))
      (my-when #f 1)
      (twice 0))
