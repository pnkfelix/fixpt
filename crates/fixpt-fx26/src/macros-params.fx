;;; Typed hygienic macros, in FX-26: the binding structure of a program's
;;; `module-parameters` (`macros.rs`'s `parameters_sig`), and the addresses
;;; it is said at. Part of the expander: loaded by `macros-nodes.fx`, which
;;; gives it on.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define types-module ((proj (load-module "fx26:macros-types.fx") rs re rm rc rp)))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types atom (type syn))
(import parser-module syn-symbol? syn-symbol syn-name len nth (type syns-a))
(import types-module proper-items name-in? s-export s-pair s-nil s-union s-dvar s-data s-bvar
        s-type bind-rib bind-cage ring-rib ring-shape (type addr sty entries rings))

;; Address `p` and one step more, a car's (`#t`) or a cdr's.
(define addr+ (->* (addr bool) addr) (lambda (p step) (append p (the addr (list step)))))
(define addr-falses (->* (addr int) addr)
  (lambda (a k) (if (= k 0) a (addr-falses (addr+ a #f) (- k 1)))))
;; The binding structure of a program's `module-parameters`' list `bs`:
;; each a value's binder, its type in the scope of those before it, or a
;; description's; each module included in the items (`binder-included?`),
;; as the checkers make the file (`macros.rs`'s `parameters_sig`).
(define parameters-sig (->* (syn) sty)
  (lambda (bs)
    (let ((ps (proper-items bs)))
      (s-export (s-pair (parameters-list ps) (s-nil))
                (bind-cage (cons (ring-rib (parameter-entries ps 0)) (parameter-shapes ps 0)))))))
(define parameters-list (->* (syns-a) sty)
  (lambda (ps)
    (if (null? ps)
        (s-nil)
        (s-pair (s-union (list (if (binder-is-kind? (car ps))
                                   (s-export (s-pair (s-dvar) (s-data))
                                             (bind-rib (list (tuple (list #t) 4))))
                                   (s-export (s-pair (s-bvar) (s-pair (s-type) (s-data)))
                                             (bind-rib (list (tuple (list #t) 1)))))))
                (parameters-list (cdr ps))))))
(define parameter-entries (->* (syns-a int) entries)
  (lambda (ps k)
    (if (null? ps)
        nil
        (cons (tuple (cons #t (addr+ (addr-falses nil k) #t)) 2)
              (parameter-entries (cdr ps) (+ k 1))))))
(define parameter-shapes (->* (syns-a int) rings)
  (lambda (ps k)
    (cond ((null? ps) nil)
          ((or (binder-is-kind? (car ps)) (not (binder-included? (car ps))))
           (parameter-shapes (cdr ps) (+ k 1)))
          (else (cons (ring-shape (cons #t (addr+ (addr+ (addr-falses nil k) #t) #t)))
                      (parameter-shapes (cdr ps) (+ k 1)))))))
;; Whether module parameter `b`, not a kind's binder, is included in its
;; file's items: with no mark, for now, or marked `#:unqualified`
;; (`parse::binder_included`).
(define binder-included? (->* (syn) bool)
  (lambda (b)
    (let ((parts (proper-items b)))
      (or (= (len parts) 2) (and (= (len parts) 3) (keyword-is? (nth parts 2) 'unqualified))))))
;; Whether module parameter `b` binds a description, `(name kind)` or `(r
;; region p)`; else it is `(m T)`, `(m T #:qualified)` or `(m T
;; #:unqualified)` (or `(m T qualified)`, refused after), a module
;; (`parse::binder_is_kind`).
(define keyword-is? (->* (syn symbol) bool)
  (lambda (s k)
    (tagcase s (atom (d a b x) (and (keyword? d) (symbol=? (keyword->symbol d) k))) (else y #f))))
(define binder-is-kind? (->* (syn) bool)
  (lambda (b)
    (let ((parts (proper-items b)))
      (cond ((= (len parts) 2) (kind-form? (nth parts 1)))
            ((= (len parts) 3)
             (or (kind-form? (nth parts 1))
                 (not (or (keyword-is? (nth parts 2) 'qualified)
                          (keyword-is? (nth parts 2) 'unqualified)
                          (and (syn-symbol? (nth parts 2))
                               (string=? (syn-name (nth parts 2)) "qualified"))))))
            (else #t)))))
(define kind-form? (->* (syn) bool)
  (lambda (k)
    (let ((parts (proper-items k)))
      (if (not (null? parts))
          (and (syn-symbol? (car parts)) (string=? (syn-name (car parts)) "=>"))
          (and (syn-symbol? k)
               (name-in? (syn-symbol k)
                         (list 'region 'place 'effect 'type 'data 'sendable 'flat 'size 'conv)))))))
