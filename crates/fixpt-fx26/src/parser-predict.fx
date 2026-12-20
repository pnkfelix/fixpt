;;; The FX-26 parser, in FX-26: cost predictions taken out of a program's
;;; forms as read, before any is expanded, as the Rust front end's
;;; `predict.rs` takes them (`take_cost_predictions`), clause for clause and
;;; with its errors at its places (`docs/research/cost-predictions.md`, §2).
;;; What is kept of each is its bound, `#:at-most E`, with the sizes in
;;; scope where it is written, for the checker to check as an `int` and
;;; pure (`t-cost-bound`) before the form it is written in, as the Rust
;;; checker checks it (`check_cost_predictions`). Part of the parser, after
;;; `parser.fx`, before `parser-top.fx`.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
;; Only types, and what holds no state: the parser's failing, its parsing and
;; its numbering are given, by `parser-top.fx`, so that they are its own.
(define reader-types ((proj (load-module "fx26:eager-reader-types.fx") rs re rm rc)))
(import reader-types atom lst dotted vec (type syn))
(define syn-module ((proj (load-module "fx26:syn.fx") rs re rm rc)))
(import syn-module syn->datum)
(define parser-types ((proj (load-module "fx26:parser-types.fx") rs re rm rc rp)))
(import parser-types t-cost-bound e-unit p-ok p-err t-exp
        (type syns-a names exp top top-list presult) (effect parses tree-builds))
(define-type fails (subr parses (string int int) void))

(define syn-start (->* (syn) int)
  (lambda (s)
    (tagcase s
      (atom (d a b x) a) (lst (i d a b x) a) (dotted (i t d a b x) a) (vec (i d a b x) a))))
(define syn-end (->* (syn) int)
  (lambda (s)
    (tagcase s
      (atom (d a b x) b) (lst (i d a b x) b) (dotted (i t d a b x) b) (vec (i d a b x) b))))
(define syn-symbol? (->* (syn) bool)
  (lambda (s) (tagcase s (atom (d a b x) (symbol? d)) (else y #f))))
(define syn-head (->* (syn) symbol)
  (lambda (s) (tagcase s (atom (d a b x) (if (symbol? d) d '|()|)) (else y '|()|))))
(define syn-datums (->* (syns-a) (listof datum acyclic))
  (lambda (xs) (if (null? xs) nil (cons (syn->datum (car xs)) (syn-datums (cdr xs))))))
(define len (->* (syns-a) int) (lambda (xs) (if (null? xs) 0 (+ 1 (len (cdr xs))))))
(define nth (->* (syns-a int) syn)
  (lambda (xs i) (if (= i 0) (car xs) (nth (cdr xs) (- i 1)))))
;; Fail with `message`, at `s`.
(define pfail (->* (fails string syn) void)
  (lambda (f message s) (f message (syn-start s) (syn-end s))))

;; A bound kept: the sizes in scope, the first named first, and `E`.
(define-type bound (productof (1 names) (2 syn)))
(define-type bounds (listof bound acyclic))

;; The walk's state: the sizes in scope, the last named first; whether it
;; is in a top-level `define-rec`'s bindings; the form it is in; and each
;; bound kept, the last first.
(define scope (ref names rs) (new nil))
(define in-top-rec (ref bool rs) (new #f))
(define top-at (ref int rs) (new -1))
(define top-end (ref int rs) (new -1))
(define kept-bounds (ref bounds rs) (new nil))

(define where-usage string
  (string-append "a cost prediction is written on a collection in a parameter's type, after a "
                 "recursive binding's type, or last in a call of an operation that walks a "
                 "collection"))
(define ctor-usage string
  (string-append "a cost prediction is written on a collection's constructor (listof, nlist, "
                 "arrayof, narrayof, flatarrayof, stringof, string, bytevectorof, utf8, bytes, "
                 "str, mapping, eqtable), or on a name for one"))
(define collection-ctor? (->* (symbol) bool)
  (lambda (h)
    (case h
      ((listof nlist arrayof narrayof flatarrayof stringof string bytevectorof utf8 bytes str
        mapping eqtable) #t)
      (else #f))))
(define walking-op? (->* (symbol) bool)
  (lambda (h)
    (case h
      ((append reverse list-length length list->array array->list equal? mapping-for-each
        string-append substring string-copy string->list list->string) #t)
      (else #f))))

;; The prediction keyword `s` is, `|()|` if none.
(define kw (->* (syn) symbol)
  (lambda (s)
    (tagcase s
      (atom (d a b x)
        (if (keyword? d)
            (case (keyword->symbol d) ((of-size) 'of-size) ((at-most) 'at-most)
                  ((at-least) 'at-least) (else '|()|))
            '|()|))
      (else y '|()|))))
(define kw? (->* (syn) bool) (lambda (s) (not (symbol=? (kw s) '|()|))))
(define any-kw (->* (syns-a) syns-a)
  (lambda (xs) (cond ((null? xs) nil) ((kw? (car xs)) xs) (else (any-kw (cdr xs))))))
(define list-items (->* (syn) syns-a)
  (lambda (s) (tagcase s (lst (items d a b x) items) (else y nil))))
(define list? (->* (syn) bool)
  (lambda (s) (tagcase s (lst (items d a b x) #t) (else y #f))))
;; Whether `s` has a prediction keyword anywhere in it.
(define has-predictions? (->* (syn) bool)
  (lambda (s) (any-has? (list-items s))))
(define any-has? (->* (syns-a) bool)
  (lambda (xs)
    (and (not (null? xs))
         (or (kw? (car xs)) (has-predictions? (car xs)) (any-has? (cdr xs))))))
(define head-name (->* (syns-a) symbol)
  (lambda (xs) (if (null? xs) '|()| (syn-head (car xs)))))
;; `s`, a list, with items `xs`, where it was.
(define rebuilt (->* (syn syns-a) syn)
  (lambda (s xs) (tagcase s (lst (items d a b x) (lst xs (syn-datums xs) a b x)) (else y s))))
(define take (->* (syns-a int) syns-a)
  (lambda (xs n) (if (or (= n 0) (null? xs)) nil (cons (car xs) (take (cdr xs) (- n 1))))))
(define drop-n (->* (syns-a int) syns-a)
  (lambda (xs n) (if (or (= n 0) (null? xs)) xs (drop-n (cdr xs) (- n 1)))))
(define cat (->* (syns-a syns-a) syns-a)
  (lambda (xs ys) (if (null? xs) ys (cons (car xs) (cat (cdr xs) ys)))))
(define first-kw-at (->* (syns-a int int) int)
  (lambda (xs i to)
    (cond ((>= i to) -1) ((kw? (nth xs i)) i) (else (first-kw-at xs (+ i 1) to)))))

;; A clause read: whether there is one, where it starts, the size it names
;; and its bound, each a list of none or one.
(define-type clause (productof (1 bool) (2 syns-a) (3 names) (4 syns-a)))
;; `items[from..to]` read as a clause, if one starts there: every item from
;; the first prediction keyword on must be one, with its value. The items
;; less the clause, and the clause.
(define take-clause (->* (fails syns-a int int) (productof (1 syns-a) (2 clause)))
  (lambda (f items from to)
    (let ((start (first-kw-at items from to)))
      (if (< start 0)
          (product (1 items) (2 (product (1 #f) (2 (the syns-a nil)) (3 (the names nil))
                                          (4 (the syns-a nil)))))
          (let ((c (product (1 #t) (2 (the syns-a (list (nth items start))))
                            (3 (the names nil)) (4 (the syns-a nil)))))
            (product (1 (cat (take items start) (drop-n items to)))
                     (2 (clause-from f items start to c))))))))
(define clause-from (->* (fails syns-a int int clause) clause)
  (lambda (f items i to c)
    (if (>= i to)
        c
        (let* ((k (nth items i)) (w (kw k)))
          (begin
            (if (symbol=? w '|()|)
                (pfail f (string-append "a cost prediction is written last: `#:of-size n` then "
                                      "`#:at-most E`, after the rest")
                       k)
                #u)
            (if (< (+ i 1) to)
                #u
                (pfail f (string-append "`#:" (symbol->string w) "` takes a value after it") k))
            (let ((v (nth items (+ i 1))))
              (clause-from
               f items (+ i 2) to
               (case w
                 ((of-size)
                  (begin
                    (if (null? (extract c 3)) #u (pfail f "`#:of-size` once" k))
                    (if (null? (extract c 4))
                        #u
                        (pfail f "`#:of-size n` comes before `#:at-most E`" k))
                    (if (syn-symbol? v) #u (pfail f "`#:of-size` names a size: a name" v))
                    (product (1 #t) (2 (extract c 2)) (3 (the names (list (syn-head v))))
                             (4 (extract c 4)))))
                 ((at-most)
                  (begin
                    (if (null? (extract c 4)) #u (pfail f "`#:at-most` once" k))
                    (product (1 #t) (2 (extract c 2)) (3 (extract c 3))
                             (4 (the syns-a (list v))))))
                 (else (pfail f "`#:at-least`, a lower bound, is reserved and not yet implemented"
                              k))))))))))

;; Clause `c`'s bound kept, with the sizes `ns` in scope (the last first).
(define keep-bound! (->* (names clause) unit)
  (lambda (ns c)
    (if (null? (extract c 4))
        #u
        (set kept-bounds (the bounds (cons (product (1 (reverse ns)) (2 (car (extract c 4))))
                                           (get kept-bounds)))))))
;; `c` kept with the sizes in scope; the size it names in scope after it.
(define record! (->* (clause) unit)
  (lambda (c)
    (begin (keep-bound! (get scope) c)
           (if (null? (extract c 3)) #u (set scope (the names (cons (car (extract c 3))
                                                                    (get scope))))))))

;; `s` with its predictions taken out; the sizes it names in scope only in
;; it.
(define walk (->* (fails syn) syn)
  (lambda (f s)
    (let* ((was (get scope)) (r (walk-giving f s))) (begin (set scope was) r))))
(define walk-each (->* (fails syns-a) syns-a)
  (lambda (f xs) (if (null? xs) nil (let ((x (walk f (car xs)))) (cons x (walk-each f (cdr xs)))))))
;; `walk`, the sizes `s` names left in scope after it: of a procedure type,
;; its parameters', for the loop and body its binding qualifies.
(define walk-giving (->* (fails syn) syn)
  (lambda (f s)
    (if (not (has-predictions? s))
        s
        (let* ((items (list-items s)) (n (len items)) (h (head-name items)))
          (case h
            ((quote quasiquote syntax-rules define-syntax let-syntax letrec-syntax
              er-macro-transformer ir-macro-transformer) s)
            ((define define*) (if (>= n 4) (rebuilt s (binding f items 1 s)) (walk-rest f s items)))
            ((define-rec)
             (let* ((was (get in-top-rec))
                    (on (set in-top-rec (and (= (get top-at) (syn-start s))
                                             (= (get top-end) (syn-end s)))))
                    (out (cons (car items) (bindings f (cdr items)))))
               (begin (set in-top-rec was) (rebuilt s out))))
            ((letrec)
             (if (>= n 2)
                 (let* ((bs (nth items 1))
                        (bs2 (if (list? bs) (rebuilt bs (bindings f (list-items bs))) bs))
                        (body (walk-each f (drop-n items 2))))
                   (rebuilt s (cons (car items) (cons bs2 body))))
                 (walk-rest f s items)))
            (else
             (walk-rest
              f s
              (cond ((symbol=? h 'subr)
                     (let ((at (if (and (>= n 5) (symbol=? (head-name (list-items (nth items 1)))
                                                            'conv))
                                   3
                                   2)))
                       (subr-params f items at)))
                    ((symbol=? h '->) (subr-params f items 1))
                    ((symbol=? h 'lambda) (lambda-params f items 1))
                    ((symbol=? h 'rlambda) (lambda-params f items 2))
                    ((walking-op? h)
                     (let* ((r (take-clause f items 1 n)) (c (extract r 2)))
                       (begin (if (extract c 1) (record! c) #u) (extract r 1))))
                    (else items)))))))))
;; `s` of items `items`, each walked; none a prediction keyword left.
(define walk-rest (->* (fails syn syns-a) syn)
  (lambda (f s items)
    (let ((k (any-kw items)))
      (if (null? k) (rebuilt s (walk-each f items)) (pfail f where-usage (car k))))))
(define bindings (->* (fails syns-a) syns-a)
  (lambda (f bs)
    (if (null? bs) nil (let ((b (binding-list f (car bs)))) (cons b (bindings f (cdr bs)))))))
;; A binding `(name type clause … init)`, as `define-rec` and `letrec`
;; write each.
(define binding-list (->* (fails syn) syn)
  (lambda (f b)
    (let ((parts (list-items b)))
      (if (or (not (list? b)) (< (len parts) 3))
          b
          (let* ((was (get scope)) (out (binding f (cons b parts) 1 b)))
            (begin (set scope was) (rebuilt b (cdr out))))))))
;; `items`, of which `items[name]` is a binding's name, the next its type,
;; the last its value: a clause between the type and the value is the
;; loop's. The type walked first, the sizes its parameters name left in
;; scope for the loop's clause and the value.
(define binding (->* (fails syns-a int syn) syns-a)
  (lambda (f items name form)
    (begin
      (if (and (> (len items) (+ name 1)) (kw? (nth items (+ name 1))))
          (pfail f "a loop's cost prediction comes after its type" (nth items (+ name 1)))
          #u)
      (let* ((r (take-clause f items (+ name 2) (- (len items) 1)))
             (kept (extract r 1)) (c (extract r 2))
             (k (any-kw (take kept (+ name 1))))
             (checked (if (null? k) #u (pfail f where-usage (car k))))
             (ty (walk-giving f (nth kept (+ name 1))))
             (was (get in-top-rec))
             (off (set in-top-rec #f))
             (recorded (if (extract c 1)
                           (begin (if (syn-symbol? (nth items name))
                                      #u
                                      (pfail f "a name" (nth items name)))
                                  (record! c))
                           #u))
             (rest (walk-each f (drop-n kept (+ name 2)))))
        (begin (set in-top-rec was)
               (cat (take kept (+ name 1)) (cons ty rest)))))))

;; A procedure type's items, its parameter list at `items[at]`, each
;; parameter's type's predictions taken out.
(define subr-params (->* (fails syns-a int) syns-a)
  (lambda (f items at)
    (if (or (<= (len items) at) (not (list? (nth items at))))
        items
        (let ((ps (nth items at)))
          (cat (take items at) (cons (rebuilt ps (subr-each f (list-items ps)))
                                     (drop-n items (+ at 1))))))))
(define subr-each (->* (fails syns-a) syns-a)
  (lambda (f ps)
    (if (null? ps)
        nil
        (let* ((p (car ps)) (l (list-items p))
               (x (if (and (list? p) (= (len l) 3) (syn-symbol? (nth l 1))
                           (string=? (symbol->string (syn-head (nth l 1))) ":"))
                      (rebuilt p (list (nth l 0) (nth l 1) (type-preds f (nth l 2))))
                      (type-preds f p))))
          (cons x (subr-each f (cdr ps)))))))
;; A `lambda`'s items, its parameter list at `items[at]`.
(define lambda-params (->* (fails syns-a int) syns-a)
  (lambda (f items at)
    (if (or (<= (len items) at) (not (list? (nth items at))))
        items
        (let ((ps (nth items at)))
          (cat (take items at) (cons (rebuilt ps (lambda-each f (list-items ps)))
                                     (drop-n items (+ at 1))))))))
(define lambda-each (->* (fails syns-a) syns-a)
  (lambda (f ps)
    (if (null? ps)
        nil
        (let* ((p (car ps)) (l (list-items p))
               (x (if (and (list? p) (= (len l) 2))
                      (rebuilt p (list (nth l 0) (type-preds f (nth l 1))))
                      p)))
          (cons x (lambda-each f (cdr ps)))))))
;; Type `t`, its constructors' predictions taken out and kept, each after
;; those within it. A procedure type in it is left to the walk, as its
;; parameters are its own.
(define type-preds (->* (fails syn) syn)
  (lambda (f t)
    (let ((items (list-items t)))
      (if (or (not (list? t)) (null? items) (symbol=? (head-name items) 'subr)
              (symbol=? (head-name items) '->))
          t
          (let* ((r (take-clause f items 1 (len items))) (kept (extract r 1)) (c (extract r 2))
                 (checked
                  (if (and (extract c 1)
                           (not (and (= (len kept) 1) (syn-symbol? (car kept))))
                           (not (collection-ctor? (head-name kept))))
                      (pfail f ctor-usage (car (extract c 2)))
                      #u))
                 ;; Its own bound sees the sizes before it; the levels in it
                 ;; its size too, in scope from here on.
                 (before (get scope))
                 (named (if (null? (extract c 3))
                            #u
                            (set scope (the names (cons (car (extract c 3)) (get scope))))))
                 (parts (cons (car kept) (types-each f (cdr kept))))
                 (out (if (and (= (len parts) 1) (extract c 1)) (car parts) (rebuilt t parts))))
            (begin (if (extract c 1) (keep-bound! before c) #u) out))))))
(define types-each (->* (fails syns-a) syns-a)
  (lambda (f xs)
    (if (null? xs) nil (let ((x (type-preds f (car xs)))) (cons x (types-each f (cdr xs)))))))

;; The entry point: each of `forms` with its cost predictions taken out,
;; and the bounds written in it, in the order written.
(define take-predictions (->* (fails syns-a) (listof (productof (1 syn) (2 bounds)) acyclic))
  (lambda (f forms)
    (if (null? forms)
        nil
        (let* ((form (car forms))
               (begun (begin (set top-at (syn-start form)) (set top-end (syn-end form))
                             (set scope nil) (set in-top-rec #f) (set kept-bounds nil)))
               (x (walk f form))
               (bs (reverse (get kept-bounds))))
          (cons (product (1 x) (2 bs)) (take-predictions f (cdr forms)))))))

;; The bounds of each form `predictions-taken!` was last given, in order,
;; those of the forms parsed so far gone (`next-bound-tops!`).
(define form-bounds (ref (listof bounds acyclic) rs) (new nil))
;; How many bounds have been parsed, in every text: each is numbered in a walk
;; of its own, apart from the program's (`number-aside`), of reading minus it.
(define bounds-parsed (ref int rs) (new 0))
;; A program's forms `forms`, their cost predictions taken out, and their
;; bounds kept for `next-bound-tops!`; a refusal by `f`, the parser's
;; `pfail-at`.
(define predictions-taken! (->* (syns-a fails) syns-a)
  (lambda (forms f)
    (let ((xs (take-predictions f forms)))
      (begin (set form-bounds (bounds-of xs)) (forms-of xs)))))
(define forms-of (->* ((listof (productof (1 syn) (2 bounds)) acyclic)) syns-a)
  (lambda (xs) (if (null? xs) nil (cons (extract (car xs) 1) (forms-of (cdr xs))))))
(define bounds-of (->* ((listof (productof (1 syn) (2 bounds)) acyclic)) (listof bounds acyclic))
  (lambda (xs) (if (null? xs) nil (cons (extract (car xs) 2) (bounds-of (cdr xs))))))
;; The next form's bounds, each parsed by `parse` (the parser's `parse-exp`),
;; its failure caught at `tag` (the parser's `parse-tag`), and numbered by
;; `number` (`parser-ids.fx`'s `number-aside`), as forms for the checker to
;; check (`t-cost-bound`).
(define-type parse-with (subr parses (syn) exp))
(define-type number-with (subr parses (int exp) exp))
(define-type tag-with (prompt-tag presult presult (maxeff tree-builds (write rs) spin) rp))
(define next-bound-tops! (->* (tag-with parse-with number-with) top-list)
  (lambda (tag parse number)
    (let ((q (get form-bounds)))
      (if (null? q)
          nil
          (begin (set form-bounds (cdr q)) (bound-tops tag parse number (car q)))))))
(define bound-tops (->* (tag-with parse-with number-with bounds) top-list)
  (lambda (tag parse number bs)
    (if (null? bs)
        nil
        (let* ((n (begin (set bounds-parsed (+ (get bounds-parsed) 1)) (get bounds-parsed)))
               (s (extract (car bs) 2))
               (r (prompt tag (p-ok (list (t-exp (parse s)))) (lambda (r) r)))
               (made (tagcase r
                       (p-ok (ts) (tagcase (car ts)
                                    (t-exp (e) (t-cost-bound (extract (car bs) 1) e ""))
                                    (else y (car ts))))
                       (p-err (why a b) (t-cost-bound nil (e-unit a b 0 0) why))))
               (numbered (tagcase made
                           (t-cost-bound (ns e why) (t-cost-bound ns (number (- 0 n) e) why))
                           (else y made))))
          (cons numbered (bound-tops tag parse number (cdr bs)))))))
