; Rejected: an abstract type constructor shows no `#:show` (TODO.md §359).
(define m (the (moduleof (abs (f (a type)) type #:show "f")) (module (define-type (f (a type)) a))))
