;;; Typed hygienic macros, in FX-26: what the expander asks of syntax,
;;; which no syntax type is of (`macros-types.fx`, which loads it and gives
;;; what its parts ask for).

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define parser-module ((proj (load-module "fx26:parser.fx") rs re rm rc rp)))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst dotted vec (type syn))
(import parser-module syn-symbol? syn-symbol syn-name len nth (type syns-a names))
(define kernel (load-module "fx26:macros-kernel.fx"))
(define tables (load-module "fx26:table.fx"))
(import tables make-table table-ref table-set! symbol-hash (type table))

;; Whether `s` is `()`.
(define syn-nil? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (atom (d a b x) (null? d))
      (lst (items d a b x) (null? items))
      (else y #f))))
;; Whether `s` is a keyword, `#:name`.
(define syn-keyword? (->* (syn) bool)
  (lambda (s) (tagcase s (atom (d a b x) (keyword? d)) (else y #f))))
;; Whether `s` is an integer, as a program's label by position may be.
(define syn-number? (->* (syn) bool)
  (lambda (s) (tagcase s (atom (d a b x) (datum-int? d)) (else y #f))))
;; A list's car and cdr, the cdr a list of the rest (or the tail), in a list
;; of two; none if `s` is no pair.
(define split (->* (syn) syns-a)
  (lambda (s)
    (tagcase s
      (lst (items d a b x)
        (if (null? items)
            nil
            (list (car items)
                  (if (null? (cdr items))
                      (atom '() a b x)
                      (lst (cdr items) (if (pair? d) (cdr d) d) a b x)))))
      (dotted (items tail d a b x)
        (list (car items)
              (if (null? (cdr items))
                  tail
                  (dotted (cdr items) tail (if (pair? d) (cdr d) d) a b x))))
      (else y nil))))
;; `d`, a datum, as syntax at no place.
(define datum->syn (->* (datum) syn)
  (lambda (d)
    (if (pair? d)
        (let ((parts (datum-parts d)))
          (if (null? (cdr parts))
              (lst (car parts) d 0 0 0)
              (dotted (car parts) (car (car (cdr parts))) d 0 0 0)))
        (atom d 0 0 0))))
;; A pair's elements as syntax, and its tail if it is not `()`, in a list.
(define datum-parts (->* (datum) (listof syns-a acyclic))
  (lambda (d)
    (letrec ((go (subr (maxeff (read @globals) spin) (datum) syns-a)
               (lambda (x) (if (pair? x) (cons (datum->syn (car x)) (go (cdr x))) nil)))
             (end (subr (maxeff (read @globals) spin) (datum) datum)
               (lambda (x) (if (pair? x) (end (cdr x)) x))))
      (let ((e (end d)))
        (if (null? e)
            (list (go d))
            (list (go d) (the syns-a (list (atom e 0 0 0)))))))))

;; `s` written as the Rust front end's `write_syntax` writes it, for what
;; is said of it.
(define show-syn (->* (syn) string)
  (lambda (s)
    (tagcase s
      (lst (items d a b x) (show-list items))
      (dotted (items tail d a b x)
        (string-append "(" (show-each items) " . " (show-syn tail) ")"))
      (vec (items d a b x) (string-append "#(" (show-each items) ")"))
      (atom (d a b x) (show-datum d)))))
(define show-each (->* (syns-a) string)
  (lambda (xs)
    (cond ((null? xs) "")
          ((null? (cdr xs)) (show-syn (car xs)))
          (else (string-append (show-syn (car xs)) " " (show-each (cdr xs)))))))
;; A list of `items`, as `show-syn` writes one: a tagged literal's,
;; `(literal:tag #utf8"text")`, as it reads, `#Ltag"text"`.
(define show-list (->* (syns-a) string)
  (lambda (items)
    (let ((tagged (if (and (pair? items) (pair? (cdr items)) (null? (cdr (cdr items))))
                      (show-tagged (car items) (car (cdr items)))
                      "")))
      (cond ((not (string=? tagged "")) tagged)
            ((null? items) "()")
            (else (string-append "(" (show-each items) ")"))))))
;; `#Ltag"text"` if `h` is the name `literal:tag` and `t` a `utf8`; else "".
(define show-tagged (->* (syn syn) string)
  (lambda (h t)
    (tagcase h
      (atom (hd a b x)
        (tagcase t
          (atom (td c e y)
            (if (symbol? hd) (if (utf8? td) (tagged-text (§symbol->string hd) td) "") ""))
          (else z "")))
      (else z ""))))
(define tagged-text (->* (string utf8) string)
  (lambda (h u)
    (let ((n (string-length h)))
      (if (and (> n 8) (string=? (substring h 0 8) "literal:") (tag-chars? h 8))
          (string-append "#L" (substring h 8 n) (§written (utf8->string u)))
          ""))))
;; Whether `s`'s characters from `i` are a tag's: ASCII letters, digits and
;; `-` (the reader's `tag-chars?`).
(define tag-chars? (->* (string int) bool)
  (lambda (s i)
    (or (= i (string-length s))
        (let ((k (char->integer (string-ref s i))))
          (and (or (and (>= k 48) (<= k 57)) (and (>= k 65) (<= k 90))
                   (and (>= k 97) (<= k 122)) (= k 45))
               (tag-chars? s (+ i 1)))))))
;; Bytevector `v`'s bytes up to `i`, space-separated, before `acc`.
(define show-bytes (->* (bytevector int string) string)
  (lambda (v i acc)
    (if (< i 0)
        acc
        (show-bytes v (- i 1)
                    (string-append (int->string (u8->int (bytevector-u8-ref v i)))
                                   (if (string=? acc "") "" (string-append " " acc)))))))
(define show-datum (->* (datum) string)
  (lambda (d)
    (cond ((null? d) "()")
          ;; As the machines write it, by their writer (`§written`): a
          ;; symbol between bars where it would not read back bare.
          ((or (symbol? d) (keyword? d) (string? d) (utf8? d) (char? d)) (§written d))
          ((bytevector? d)
           (string-append "#u8(" (string-append (show-bytes d (- (bytevector-length d) 1) "") ")")))
          ((int? d) (int->string d))
          ((f64? d) (f64->string d))
          ((bool? d) (if d "#t" "#f"))
          ((unit? d) "#u")
          (else "…"))))

;;; ------------------------------------------------------------ names

;; The kernel's words, each a table of its words made once: a name found
;; by its symbol's hash, made when it was interned (as Larceny's `case` on
;; symbols finds one, Clinger, "Rapid Case Dispatch in Scheme", 2006), not
;; by a walk of the list (140 symbols, most names none of them).
(define words-into (subr (maxeff (read @globals) spin (read rs) (write rs) (alloc rs))
                          ((table symbol bool rs) datum) (table symbol bool rs))
  (lambda (t ws)
    (if (pair? ws)
        (begin (if (symbol? (car ws)) (table-set! t (car ws) #t) #u) (words-into t (cdr ws)))
        t)))
(define words-table (subr (maxeff (read @globals) spin (read rs) (write rs) (alloc rs))
                          (datum) (table symbol bool rs))
  (lambda (ws) (words-into (the (table symbol bool rs) (make-table symbol-hash symbol=?)) ws)))
(define reserved-table (table symbol bool rs)
  (words-into (words-table (with kernel reserved-words))
              '(|#%fx| |#%toplevel| define-syntax define-syntax-rec)))
(define description-words (table symbol bool rs) (words-table (with kernel description-words)))
(define description-heads (table symbol bool rs) (words-table (with kernel description-heads)))
(define type-forms (table symbol bool rs) (words-table (with kernel type-forms)))
;; Whether `name` is a form's, `#%fx`, `#%toplevel` or `define-syntax`: never
;; bound, so never a binder or a variable.
(define reserved? (->* (string) bool)
  (lambda (name) (reserved-sym? (§string->symbol name))))
(define reserved-sym? (->* (symbol) bool) (lambda (n) (table-ref reserved-table n #f)))
;; Whether `name` is a word of descriptions (the kernel's): one read
;; anywhere (`pure`, `heap`, a region constant `@r`, or a name already
;; `#%`'s), or, `head`, one a list's head may be (`subr`, `listof`).
(define desc-word? (->* (string bool) bool)
  (lambda (name head)
    (or (and (> (string-length name) 0) (char=? (string-ref name 0) #\@))
        (and (> (string-length name) 1) (string=? (substring name 0 2) "#%"))
        (let ((n (§string->symbol name)))
          (or (table-ref description-words n #f) (and head (table-ref description-heads n #f)))))))
;; Whether `name` is a type form's head (the kernel's `type-forms`), whose
;; template makes a description.
(define type-form? (->* (string) bool)
  (lambda (name) (table-ref type-forms (§string->symbol name) #f)))
;; Whether `s` is a name, and a reserved one.
(define reserved-syn? (->* (syn) bool)
  (lambda (s) (and (syn-symbol? s) (reserved-sym? (syn-symbol s)))))
(define name-in? (->* (symbol names) bool)
  (lambda (n ns) (and (not (null? ns)) (or (symbol=? n (car ns)) (name-in? n (cdr ns))))))

;; Whether `i` is one of `is`.
(define int-in? (->* (int (listof int acyclic)) bool)
  (lambda (i is) (and (not (null? is)) (or (= i (car is)) (int-in? i (cdr is))))))

;; Whether `s` is a lambda as the checkers take one: a `lambda`, `rlambda`
;; or `vlambda`, in `plambda`s and `the`s (`macros.rs`'s `lambda_shaped`).
(define lambda-shaped? (->* (syn) bool)
  (lambda (s)
    (let* ((items (proper-items s))
           (head (if (and (not (null? items)) (syn-symbol? (car items)))
                     (syn-name (car items))
                     "")))
      (cond ((or (string=? head "lambda") (string=? head "rlambda") (string=? head "vlambda")) #t)
            ((and (or (string=? head "plambda") (string=? head "the")) (= (len items) 3))
             (lambda-shaped? (nth items 2)))
            (else #f)))))
;; A proper list's elements; none if `s` is not one.
(define proper-items (->* (syn) syns-a)
  (lambda (s) (tagcase s (lst (items d a b x) items) (else y nil))))

;; Whether `s` is the name `...`.
(define ellipsis? (->* (syn) bool)
  (lambda (s) (and (syn-symbol? s) (string=? (syn-name s) "..."))))
;; `x` of `(x ...)`, a part repeated, in a list of one, if `s` is one.
(define ellipsis-of (->* (syn) syns-a)
  (lambda (s)
    (let ((items (proper-items s)))
      (if (and (= (len items) 2) (ellipsis? (nth items 1))) (list (car items)) nil))))
;; A keyword's name.
(define keyword-name (->* (syn) string)
  (lambda (s)
    (tagcase s
      (atom (d a b x) (if (keyword? d) (§symbol->string (keyword->symbol d)) ""))
      (else y ""))))
;; Whether `s`'s letters from `i` on are each `A` or `D`.
(define a-or-d? (->* (string int) bool)
  (lambda (s i)
    (or (= i (string-length s))
        (and (or (char=? (string-ref s i) #\A) (char=? (string-ref s i) #\D))
             (a-or-d? s (+ i 1))))))
;; The steps of `s`'s letters, the last first: from `j` on, onto `out`.
(define steps (->* (string int (listof bool acyclic)) (listof bool acyclic))
  (lambda (s j out)
    (if (= j (string-length s))
        out
        (steps s (+ j 1) (cons (char=? (string-ref s j) #\A) out)))))

;;; ------------------------------------------------------------ literals

;; The kinds of literal a syntax type names (`macros.rs`'s `Leaf`, `TODO.md`
;; §319), by number: 0 a symbol, 1 a keyword, 2 a string, 3 a `utf8`, 4 a
;; bytevector, 5 a character, 6 a boolean, 7 an integer, 8 a real, 9 unit
;; (`#u`, `TODO.md` §371). No two overlap; none is a list or `()`.
(define leaf-names (listof string acyclic)
  (list "symbol" "keyword" "string" "utf8" "bytevector" "char" "boolean" "integer" "real" "unit"))
;; The number of the kind named `n`, -1 if none is.
(define leaf-named (->* (string) int) (lambda (n) (leaf-index n leaf-names 0)))
(define leaf-index (->* (string (listof string acyclic) int) int)
  (lambda (n ns i)
    (cond ((null? ns) -1) ((string=? n (car ns)) i) (else (leaf-index n (cdr ns) (+ i 1))))))
;; Kind `c`'s name, and as a refusal says it: "a symbol", "an integer".
(define leaf-name (->* (int) string) (lambda (c) (leaf-nth c leaf-names)))
(define leaf-nth (->* (int (listof string acyclic)) string)
  (lambda (c ns) (cond ((null? ns) "") ((= c 0) (car ns)) (else (leaf-nth (- c 1) (cdr ns))))))
(define leaf-said (->* (int) string)
  (lambda (c) (string-append (if (or (= c 3) (= c 7)) "an " "a ") (leaf-name c))))
;; The kind of literal `s` is, -1 if none: a symbol's whether or not it is a
;; trailmark (the caller's to ask).
(define syn-leaf (->* (syn) int)
  (lambda (s)
    (tagcase s
      (atom (d a b x)
        (cond ((symbol? d) 0) ((keyword? d) 1) ((string? d) 2) ((utf8? d) 3)
              ((bytevector? d) 4) ((char? d) 5) ((bool? d) 6) ((int? d) 7) ((f64? d) 8)
              ((unit? d) 9) (else -1)))
      (else y -1))))
;; Whether a literal of kind `c` may be of a syntax type of kind `k` too
;; (`macros-types.fx`'s `kind-of` numbers; `macros.rs`'s `overlap`): a
;; symbol a binder, a name or a word; a keyword, a symbol or an integer a
;; label; never `()`, a list, a lambda, a trailmark or a transformer; what
;; an `expr` or a datum may be, anything.
(define leaf-meets? (->* (int int) bool)
  (lambda (c k)
    (cond ((or (= k 1) (= k 2) (= k 7) (= k 12)) (= c 0))
          ((= k 5) (or (= c 0) (= c 1) (= c 7)))
          ((or (= k 6) (= k 8) (= k 10) (= k 15) (= k 16)) #f)
          (else #t))))
;; `s` as written where it has no character of `cs`, `|` or `\`, else between
;; bars, a `\` before each `|` or `\`: one part of a name made of several,
;; `§syntax:fkey@instance:name`, so that the name gives its parts back
;; (`TODO.md` §366). As the Rust checker's `name_part`.
(define name-part (->* (string string) string)
  (lambda (s cs)
    (if (part-plain? s (string-append cs "|\\") 0)
        s
        (string-append "|" (part-escaped s 0 "") "|"))))
(define part-plain? (->* (string string int) bool)
  (lambda (s cs i)
    (or (= i (string-length cs))
        (and (< (string-search s (substring cs i (+ i 1)) 0) 0) (part-plain? s cs (+ i 1))))))
(define part-escaped (->* (string int string) string)
  (lambda (s i acc)
    (if (= i (string-length s))
        acc
        (let ((c (substring s i (+ i 1))))
          (part-escaped s (+ i 1) (string-append acc (if (or (string=? c "|") (string=? c "\\"))
                                                         (string-append "\\" c)
                                                         c)))))))
;; The name the importer has macro `n` of the file or instance `key` by.
(define syntax-member (->* (string symbol) symbol)
  (lambda (key n)
    (§string->symbol (string-append "§syntax:f" key ":" (name-part (§symbol->string n) ":")))))
;; The key of the file whose macro `n` internal name `i` is (`syntax-member`), its bars
;; taken off; for an instance's, its key and the instance's name, `key@instance`.
(define member-key (->* (string string) string)
  (lambda (i n)
    (part-read (substring i 9 (- (string-length i) (+ (string-length (name-part n ":")) 1))))))
;; Part `s` as `name-part` wrote it, its bars and their `\`s taken off.
(define part-read (->* (string) string)
  (lambda (s)
    (if (and (> (string-length s) 1) (string=? (substring s 0 1) "|"))
        (part-unescaped s 1 (- (string-length s) 1) "")
        s)))
(define part-unescaped (->* (string int int string) string)
  (lambda (s i end acc)
    (cond ((>= i end) acc)
          ((string=? (substring s i (+ i 1)) "\\")
           (part-unescaped s (+ i 2) end (string-append acc (substring s (+ i 1) (+ i 2)))))
          (else (part-unescaped s (+ i 1) end (string-append acc (substring s i (+ i 1))))))))
