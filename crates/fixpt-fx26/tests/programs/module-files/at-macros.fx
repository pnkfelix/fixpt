;; A module file whose instance named `x` has its macros' names apart from
;; those of the file named `at-macros.fx@x` (`modules/at-key-instances.fx`).
(module-parameters ((r region)))
(define-syntax c (macro (_) expr) (syntax-rules ((_) 1)))
