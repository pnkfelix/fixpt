;; ! a `oneof`'s members must be told apart by their shapes in the source
;; A syntax type defined is checked where it is: a symbol may be a binder.
(define-syntax t (syntax-type (oneof symbol bvar)))
1
