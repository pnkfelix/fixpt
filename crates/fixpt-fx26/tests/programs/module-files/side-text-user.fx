;; A module file with parameters, read on the side, whose path in
;; `get`, `base::all`, is at the place of the program's `user::get`,
;; and as long (`modules/side-text-paths.fx`): the comment pads it there.
(module-parameters ((base (load-moduleof "side-text-base.fx") #:qualified)))
;;                                                                     
;;                                          
(define get (subr pure () int) (lambda () base::all::n))
