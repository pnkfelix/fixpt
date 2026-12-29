;;; A program's aligned tree as its shaper asks of it (`macros-shaper.fx`):
;;; each node's parent, the list it is an element of and its place there,
;;; its list's elements, and whether it is under another node, each found
;;; once for every node when the walk begins (`tree-begin!`), so that each
;;; question is answered in time of its own, not of the program's size. A
;;; template's tree is a few dozen nodes, and these were found by climbing
;;; it; a file's is many thousands (`TODO.md` §239). Part of the expander:
;;; loaded by `macros-shaper.fx`, and loading `macros-walk.fx`, so that the
;;; shaper's nodes are these. And what of a binder's tree its kind is, a
;;; description's, which a module's shape carries; and whether two shapes
;;; are the same.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define walk-module ((proj (load-module "fx26:macros-walk.fx") rs re rm rc rp)))
(define scopes-module (with walk-module scopes-module))
(define align-module (with scopes-module align-module))
(define types-module (with align-module types-module))
(import types-module proper-items reserved-sym? (type addr))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types (type syn))
(import parser-module syn-symbol? syn-symbol syn-name mk-symbol mk-list len nth sh-module sh-fun
        sh-cell sh-product (type syns-a shapes members macro-members))
(import align-module node-kids node-path node-syn k-pair k-form k-desc k-seq)
(import walk-module addr=?)

;; Each node's parent (-1 for none); the list node each is an element of
;; (-1 for none) and its place there; each node's place in a walk of the
;; tree before and after its children; its list's elements, once asked.
(define parents (ref (arrayof int rs) rs) (new (make-array 1 -1)))
(define lists (ref (arrayof int rs) rs) (new (make-array 1 -1)))
(define places (ref (arrayof int rs) rs) (new (make-array 1 0)))
(define pres (ref (arrayof int rs) rs) (new (make-array 1 0)))
(define posts (ref (arrayof int rs) rs) (new (make-array 1 0)))
(define elems-done (ref (arrayof bool rs) rs) (new (make-array 1 #f)))
(define-type ints (listof int acyclic))
(define elems-made (ref (arrayof ints rs) rs) (new (make-array 1 (the ints nil))))
(define tops (ref (arrayof int rs) rs) (new (make-array 1 -1)))

;; The tree of nodes 0 to `n`, found.
(define tree-begin! (->* (int) unit)
  (lambda (n)
    (begin
      (set parents (the (arrayof int rs) (make-array n -1)))
      (set lists (the (arrayof int rs) (make-array n -1)))
      (set places (the (arrayof int rs) (make-array n 0)))
      (set pres (the (arrayof int rs) (make-array n -1)))
      (set posts (the (arrayof int rs) (make-array n -1)))
      (set elems-done (the (arrayof bool rs) (make-array n #f)))
      (set elems-made (the (arrayof ints rs) (make-array n (the ints nil))))
      (set tops (the (arrayof int rs) (make-array n -1)))
      (parents-from 0 n)
      (places-from 0 n)
      (numbered-from 0 n 0))))
(define parent-of (->* (int) int) (lambda (i) (if (< i 0) -1 (array-ref (get parents) i))))
;; Node `i`'s children, in order.
(define kids-of (->* (int) (listof int acyclic))
  (lambda (i)
    (tagcase (node-kids i)
      (k-pair (x y) (list x y))
      (k-form (x) (list x))
      (k-seq (x) (list x))
      (k-desc (xs) xs)
      (else y nil))))
(define parents-from (->* (int int) unit)
  (lambda (i n)
    (if (= i n) #u (begin (parent-each (kids-of i) i) (parents-from (+ i 1) n)))))
(define parent-each (->* ((listof int acyclic) int) unit)
  (lambda (xs i)
    (if (null? xs) #u (begin (array-set! (get parents) (car xs) i) (parent-each (cdr xs) i)))))

;;; ------------------------------------------------------------ places in lists

;; Each list's elements given their list node and place: a chain of pairs
;; from its head (a pair no pair's cdr is), its list a form's (the form's
;; head counted as its place 0 where the chain is the whole form) or its
;; own; a description's parts, by their order.
(define places-from (->* (int int) unit)
  (lambda (i n)
    (if (= i n)
        #u
        (begin
          (tagcase (node-kids i)
            (k-pair (x y) (if (chain-head? i) (chain-placed! i) #u))
            (k-desc (xs) (desc-placed! xs i 0))
            (else y #u))
          (places-from (+ i 1) n)))))
(define chain-head? (->* (int) bool)
  (lambda (i)
    (let ((q (parent-of i)))
      (not (and (>= q 0) (tagcase (node-kids q) (k-pair (a d) (= d i)) (else y #f)))))))
(define chain-placed! (->* (int) unit)
  (lambda (h)
    (let* ((q (parent-of h))
           (form (and (>= q 0) (tagcase (node-kids q) (k-form (x) (= x h)) (else y #f))))
           (list-node (if form q h))
           (from (if (and form (not (addr=? (node-path h) (node-path q)))) 1 0)))
      (chain-each! h list-node from))))
(define chain-each! (->* (int int int) unit)
  (lambda (c l k)
    (tagcase (node-kids c)
      ;; Placed only where `a`'s parent is this pair, as the parents array
      ;; has it (the last written), from which its place was found before.
      (k-pair (a d)
        (begin (if (= (parent-of a) c)
                   (begin (array-set! (get lists) a l) (array-set! (get places) a k))
                   #u)
               (chain-each! d l (+ k 1))))
      (else y #u))))
(define desc-placed! (->* ((listof int acyclic) int int) unit)
  (lambda (xs p k)
    (if (null? xs)
        #u
        (begin
          ;; A part twice: its first place, as a search of the parts finds it.
          (if (and (= (parent-of (car xs)) p) (< (array-ref (get lists) (car xs)) 0))
              (begin (array-set! (get lists) (car xs) p) (array-set! (get places) (car xs) k))
              #u)
          (desc-placed! (cdr xs) p (+ k 1))))))
;; The list node `b` is an element of, and its place there; (-1 . 0) if
;; none.
(define position (->* (int) (tupleof int int))
  (lambda (b)
    (if (or (< b 0) (< (array-ref (get lists) b) 0))
        (tuple -1 0)
        (tuple (array-ref (get lists) b) (array-ref (get places) b)))))
;; The nodes of node `at`'s list's elements, by place (-1 where no node is,
;; a form's head).
(define elems (->* (int) (listof int acyclic))
  (lambda (at)
    (if (array-ref (get elems-done) at)
        (array-ref (get elems-made) at)
        (let ((e (elems-found at)))
          (begin (array-set! (get elems-made) at e) (array-set! (get elems-done) at #t) e)))))
(define elems-found (->* (int) (listof int acyclic))
  (lambda (at)
    (tagcase (node-kids at)
      (k-form (x)
        (if (addr=? (node-path x) (node-path at)) (cars x) (cons -1 (cars x))))
      (k-pair (a d) (cars at))
      (k-desc (xs) xs)
      (else y nil))))
(define cars (->* (int) (listof int acyclic))
  (lambda (x) (tagcase (node-kids x) (k-pair (a d) (cons a (cars d))) (else y nil))))
;; The `k`th element of node `at`'s list, or -1.
(define elem (->* (int int) int)
  (lambda (at k) (int-at (elems at) k)))
(define int-at (->* ((listof int acyclic) int) int)
  (lambda (xs k) (cond ((null? xs) -1) ((= k 0) (car xs)) (else (int-at (cdr xs) (- k 1))))))

;;; ------------------------------------------------------------ under

;; Each node's place in a walk of the tree, before and after its children,
;; from each root, the walk's stack its own: a list may be long.
(define numbered-from (->* (int int int) unit)
  (lambda (i n k)
    (cond ((= i n) #u)
          ((< (parent-of i) 0) (numbered-from (+ i 1) n (numbered (list (tuple i #f)) k)))
          (else (numbered-from (+ i 1) n k)))))
(define numbered (->* ((listof (tupleof int bool) acyclic) int) int)
  (lambda (stack k)
    (if (null? stack)
        k
        (let ((i (extract (car stack) 1)))
          (if (extract (car stack) 2)
              (begin (array-set! (get posts) i k) (numbered (cdr stack) (+ k 1)))
              (begin (array-set! (get pres) i k)
                     (numbered (kids-pushed (kids-of i) (cons (tuple i #t) (cdr stack)))
                               (+ k 1))))))))
;; Nodes `xs` onto `stack`, the first on top.
(define kids-pushed (->* ((listof int acyclic) (listof (tupleof int bool) acyclic))
                         (listof (tupleof int bool) acyclic))
  (lambda (xs stack)
    (if (null? xs) stack (cons (tuple (car xs) #f) (kids-pushed (cdr xs) stack)))))
;; Whether node `at` is node `m` or under it, by its path (each innermost
;; step first, `path+`: `m`'s is the end of `at`'s): under the outermost
;; node of `m`'s path, which every node whose path ends with it is under.
(define under? (->* (int int) bool)
  (lambda (at m)
    (let ((t (path-top m)))
      (and (<= (array-ref (get pres) t) (array-ref (get pres) at))
           (<= (array-ref (get posts) at) (array-ref (get posts) t))))))
(define path-top (->* (int) int)
  (lambda (m)
    (let ((t (array-ref (get tops) m)))
      (if (>= t 0)
          t
          (let* ((q (parent-of m))
                 (top (if (and (>= q 0) (addr=? (node-path q) (node-path m))) (path-top q) m)))
            (begin (array-set! (get tops) m top) top))))))
;; Whether node `m` is the module a `with` opens that an expression makes, no name or path, which
;; `#%opened` names in its body (`parser-forms.fx`'s `with-module`; `macros/hygiene.rs`'s
;; `with_opened`).
(define with-opened? (->* (int) bool)
  (lambda (m)
    (let ((fi (position m)))
      (and (= (extract fi 2) 1) (>= (extract fi 1) 0) (with-headed? (node-syn (extract fi 1)))
           (expression-opened? (node-syn m))))))
;; Whether `s`, a module a `with` opens, is no name or path.
(define expression-opened? (->* (syn) bool)
  (lambda (s) (not (or (syn-symbol? s) (path-syn? s)))))
;; Whether `s` is a path to a module, `(with p x)`, `p` a name or a path.
(define path-syn? (->* (syn) bool)
  (lambda (s)
    (let ((xs (proper-items s)))
      (and (= (len xs) 3) (with-headed? s) (syn-symbol? (nth xs 2))
           (or (syn-symbol? (nth xs 1)) (path-syn? (nth xs 1)))))))
(define with-headed? (->* (syn) bool)
  (lambda (s)
    (let ((xs (proper-items s)))
      (and (not (null? xs)) (syn-symbol? (car xs))
           (or (symbol=? (syn-symbol (car xs)) 'with)
               (symbol=? (syn-symbol (car xs)) '|#%fx::with|))))))

;;; ------------------------------------------------------------ a description's kind

;; The kind of description binder `b`, as a module's shape carries it, in a list of one
;; (`macros/shapes.rs`'s `Shaper::binder_kind`, `DescKind`, `TODO.md` §341, C's rest): as its
;; definition says it, `(define-type t …)` (a generative type's, a datatype's), `(define-effect e
;; …)`, a function's `(define-type (f (p k) …) …)` or `(define-type f (dlambda ((p k) …) …))`; or
;; a `plambda`'s parameter's, `(t type)`, `(e effect)`. Written as a definition of no body,
;; `(define-type t)`, `(define-effect e)`, `(define-type (f (p k) …))`, at no place, as a frame's
;; alias of it reads it (`macros-words.fx`'s `desc-alias-item`).
(define binder-kind (->* (int) syns-a)
  (lambda (b)
    (let* ((pq (position b)) (q (extract pq 1)) (i (extract pq 2))
           (fq (position q)) (d (extract fq 1)) (l (position d)))
      (cond ((< q 0) nil)
            ((and (= i 1) (defining? (node-syn q))) (def-kind (node-syn q)))
            ((and (= i 0) (>= d 0) (= (extract fq 2) 1) (defining? (node-syn d)))
             (def-kind (node-syn d)))
            ;; A group's member's, `(name variant …)` or `((name (p k) …) variant …)`.
            ((and (= i 0) (>= d 0) (>= (extract fq 2) 1) (datatypes? (node-syn d)))
             (def-kind (member-alone (node-syn d) (node-syn q))))
            ((and (= i 0) (>= d 0) (= (extract fq 2) 0) (>= (extract l 1) 0) (>= (extract l 2) 1)
                  (datatypes? (node-syn (extract l 1))))
             (def-kind (member-alone (node-syn (extract l 1)) (node-syn d))))
            ((and (= i 0) (>= d 0) (>= (extract l 1) 0) (= (extract l 2) 1)
                  (string=? (word-of (node-syn (extract l 1))) "plambda"))
             (param-kind (node-syn q)))
            (else nil)))))
;; `s`'s head's name, `w` of `#%fx::w` a kernel's word; "" if none.
(define word-of (->* (syn) string)
  (lambda (s)
    (let* ((xs (proper-items s))
           (n (if (and (not (null? xs)) (syn-symbol? (car xs))) (syn-name (car xs)) ""))
           (k (string-length n)))
      (if (and (> k 6) (string=? (substring n 0 6) "#%fx::")
               (reserved-sym? (§string->symbol (substring n 6 k))))
          (substring n 6 k)
          n))))
;; A group of datatypes, and its member `m` as that datatype's own definition.
(define datatypes? (->* (syn) bool) (lambda (s) (string=? (word-of s) "define-datatypes")))
(define member-alone (->* (syn syn) syn)
  (lambda (group m) (mk-list (cons (car (proper-items group)) (proper-items m)) 0 0)))
(define defining? (->* (syn) bool)
  (lambda (s)
    (let ((w (word-of s)))
      (or (string=? w "define-type") (string=? w "define-effect")
          (string=? w "define-generative") (string=? w "define-datatype")))))
;; The kind description definition `d` says, in a list of one.
(define def-kind (->* (syn) syns-a)
  (lambda (d)
    (let* ((l (proper-items d)) (t (if (< (len l) 2) d (nth l 1))) (ts (proper-items t))
           (n (cond ((syn-symbol? t) t) ((and (not (null? ts)) (syn-symbol? (car ts))) (car ts))
                    (else d)))
           (ps (cond ((not (syn-symbol? t)) (if (null? ts) nil (cdr ts)))
                     ((and (>= (len l) 3) (string=? (word-of (nth l 2)) "dlambda")
                           (>= (len (proper-items (nth l 2))) 2))
                      (proper-items (nth (proper-items (nth l 2)) 1)))
                     (else nil))))
      (if (syn-symbol? n)
          (kind-written (string=? (word-of d) "define-effect") (syn-name n) ps)
          nil))))
;; The kind of a `plambda`'s parameter `p`, `(t type)` or `(e effect)`, in a list of one.
(define param-kind (->* (syn) syns-a)
  (lambda (p)
    (let ((l (proper-items p)))
      (if (and (= (len l) 2) (syn-symbol? (car l)) (syn-symbol? (nth l 1))
               (or (string=? (syn-name (nth l 1)) "type") (string=? (syn-name (nth l 1)) "effect")))
          (kind-written (string=? (syn-name (nth l 1)) "effect") (syn-name (car l)) nil)
          nil))))
;; The kind of a module type's abstract description `n`, `(abs n k)` or `(abs (n (p k) …) k)`,
;; its parameters `ps`, `k` written `k`: a type's or an effect's; none of a region's, a place's, or
;; another written so (`DescKind::of_abs`).
(define abs-kind (->* (string syns-a syn) syns-a)
  (lambda (n ps k)
    (cond ((not (syn-symbol? k)) nil)
          ((or (string=? (syn-name k) "region") (string=? (syn-name k) "place")) nil)
          (else (kind-written (string=? (syn-name k) "effect") n ps)))))
;; `(define-type n)`, `(define-effect n)`, or `(define-type (n (p k) …))`, at no place, in a list
;; of one if each of `ps` is `(p k)`, `k` names and lists of them.
(define kind-written (->* (bool string syns-a) syns-a)
  (lambda (effect n ps)
    (let ((w (mk-symbol (if effect "define-effect" "define-type") 0 0)) (x (mk-symbol n 0 0)))
      (cond ((null? ps) (list (mk-list (list w x) 0 0)))
            ((not (all-params? ps)) nil)
            (else (list (mk-list (list w (mk-list (cons x (all-plain ps)) 0 0)) 0 0)))))))
(define all-params? (->* (syns-a) bool)
  (lambda (ps)
    (or (null? ps)
        (let ((l (proper-items (car ps))))
          (and (= (len l) 2) (syn-symbol? (car l)) (plain? (nth l 1)) (all-params? (cdr ps)))))))
(define plain? (->* (syn) bool)
  (lambda (s) (tagcase s (lst (items d a b x) (all-plain? items)) (else y (syn-symbol? s)))))
(define all-plain? (->* (syns-a) bool)
  (lambda (xs) (or (null? xs) (and (plain? (car xs)) (all-plain? (cdr xs))))))
;; `s`, names and lists of them, at no place.
(define plain (->* (syn) syn)
  (lambda (s)
    (if (syn-symbol? s) (mk-symbol (syn-name s) 0 0) (mk-list (all-plain (proper-items s)) 0 0))))
(define all-plain (->* (syns-a) syns-a)
  (lambda (xs) (if (null? xs) nil (cons (plain (car xs)) (all-plain (cdr xs))))))
;; Whether kinds `a` and `b`, each in a list of one or none, are the same.
(define kinds-same? (->* (syns-a syns-a) bool)
  (lambda (a b) (if (null? a) (null? b) (and (not (null? b)) (alike? (car a) (car b))))))
(define alike? (->* (syn syn) bool)
  (lambda (a b)
    (cond ((syn-symbol? a) (and (syn-symbol? b) (symbol=? (syn-symbol a) (syn-symbol b))))
          ((syn-symbol? b) #f)
          (else (all-alike? (proper-items a) (proper-items b))))))
(define all-alike? (->* (syns-a syns-a) bool)
  (lambda (xs ys)
    (if (null? xs)
        (null? ys)
        (and (not (null? ys)) (alike? (car xs) (car ys)) (all-alike? (cdr xs) (cdr ys))))))

;;; ------------------------------------------------------------ whether two shapes are the same

;; Whether two shapes are the same.
(define shapes=? (->* (shapes shapes) bool)
  (lambda (a b)
    (cond ((null? a) (null? b))
          ((null? b) #f)
          (else
           (tagcase (car a)
             (sh-module (v0 d0 m0)
               (tagcase (car b)
                 (sh-module (v1 d1 m1) (and (members=? v0 v1) (members=? d0 d1) (macros=? m0 m1)))
                        (else y #f)))
             (sh-fun (p0 r0)
               (tagcase (car b) (sh-fun (p1 r1) (and (shape-lists=? p0 p1) (shapes=? r0 r1)))
                        (else y #f)))
             (sh-cell (x0) (tagcase (car b) (sh-cell (x1) (shapes=? x0 x1)) (else y #f)))
             (sh-product (f0)
               (tagcase (car b) (sh-product (f1) (members=? f0 f1)) (else y #f))))))))
(define members=? (->* (members members) bool)
  (lambda (a b)
    (cond ((null? a) (null? b))
          ((null? b) #f)
          (else (and (symbol=? (extract (car a) 1) (extract (car b) 1))
                     (shapes=? (extract (car a) 2) (extract (car b) 2))
                     (kinds-same? (extract (car a) 3) (extract (car b) 3))
                     (members=? (cdr a) (cdr b)))))))
;; Whether macro members `a` and `b` are the same macros, in order.
(define macros=? (->* (macro-members macro-members) bool)
  (lambda (a b)
    (cond ((null? a) (null? b))
          ((null? b) #f)
          (else (and (symbol=? (extract (car a) 1) (extract (car b) 1))
                     (symbol=? (extract (car a) 2) (extract (car b) 2))
                     (macros=? (cdr a) (cdr b)))))))
(define shape-lists=? (->* ((listof shapes acyclic) (listof shapes acyclic)) bool)
  (lambda (a b)
    (cond ((null? a) (null? b))
          ((null? b) #f)
          (else (and (shapes=? (car a) (car b)) (shape-lists=? (cdr a) (cdr b)))))))
