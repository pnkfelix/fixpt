;;; The FX-26 parser's rule for a load's hidden global (`TODO.md` §366):
;;; `%shared:key` is defined only as the load machinery writes it,
;;; `(define %shared:key (%loaded "key" "path"))`, whose value is that
;;; file's module, so that no other value is taken for a load of `key`, and
;;; every global of that name is one. The Rust parser's
;;; `hidden_global_defined`, in the same words.
;;;
;;; A module file of the reader's regions and the parser's, as `parser.fx`
;;; is.
(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define parser-module ((proj (load-module "fx26:parser.fx") rs re rm rc rp)))
(define reader-types (with parser-module reader-types))
(import reader-types lst (type syn))
(import parser-module syn-symbol? syn-name form-of? syn-items len nth syn-string?
        syn-string (type syns-a) (effect parses))

;; How it fails: the caller's `pfail`, as this file's instance of
;; `parser.fx` is not the caller's, and its prompt tag no prompt's.
(define-type fails (subr parses (string syn) void))
;; Refused by `fail`, if `at` names `%shared:key`, but defined by `init`,
;; `(%loaded "key" "path")`, where `loaded?` (`define`'s and `define*`'s).
(define shared-checked (->* (fails syn syn bool) unit)
  (lambda (fail at init loaded?)
    (let ((n (if (syn-symbol? at) (syn-name at) "")))
      (if (or (< (string-length n) 8) (not (string=? (substring n 0 8) "%shared:")))
          #u
          (let ((key (substring n 8 (string-length n))))
            (if (and loaded? (shared-loaded? init key))
                #u
                (fail (cat (list "`" n "` is the hidden global of a load of `" key
                                 "`: only `(%loaded \"" key "\" \"path\")` defines it"))
                       at)))))))
;; The strings `ss`, one after another.
(define cat (->* ((listof string)) string)
  (lambda (ss) (if (null? ss) "" (string-append (car ss) (cat (cdr ss))))))
;; Whether `init` is `(%loaded "key" "path")`.
(define shared-loaded? (->* (syn string) bool)
  (lambda (init key)
    (and (form-of? init '%loaded)
         (let ((xs (syn-items init "a load")))
           (and (= (len xs) 3) (syn-string? (nth xs 1)) (string=? (syn-string (nth xs 1)) key)
                (syn-string? (nth xs 2)))))))
;; A `define-rec`'s bindings, refused if one binds `%shared:key`: only a
;; load's definition does.
(define shared-rec (->* (fails syns-a) syns-a)
  (lambda (fail bs)
    (begin
      (letrec ((each (subr (maxeff parses spin) (syns-a) unit)
                 (lambda (xs)
                   (if (null? xs)
                       #u
                       (begin (tagcase (car xs)
                                (lst (items d a b xpn)
                                  (if (null? items)
                                      #u
                                      (shared-checked fail (car items) (car xs) #f)))
                                (else x #u))
                              (each (cdr xs)))))))
        (each bs))
      bs)))
