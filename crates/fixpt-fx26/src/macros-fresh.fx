;;; The names the expander makes fresh, numbered within each top-level form
;;; (`macros.rs`'s `Macros::form_begin`, alike): `%x:K.N`, `K` the form's
;;; key, `N` the count of names it made so far. A form's key is a hash of
;;; what was written (`syn-hash`, every atom by its value), and, past the first form of that hash,
;;; how many came before it, `H-1`, `H-2`: two forms' keys are never one, so
;;; neither are their names, and a form's names are of it and the macros it
;;; uses alone, not of how many names the forms before it made. A module
;;; file's own forms count apart, their keys `m{F}mH`, `F` a hash of the
;;; file's key, the program's state put back after (`fresh-scope-begin!`);
;;; an importer's expansions of the file's uses, `m{F}mmH` (`file-prefix`).

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define parser-module ((proj (load-module "fx26:parser.fx") rs re rm rc rp)))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst dotted vec (type syn))
(import parser-module syn-datums syn->datum (type syns-a))

;; The form's key, the names it made, the binders the resolution renamed
;; (`%x~K.N`, `macros-shapes.fx`), its expansions, each by its number with
;; its tag (`expansion-begun!`), and each key's hash with how many forms had
;; it; the prefix of a module file's forms' keys, "" for a program's.
(define form-key (ref string rs) (new ""))
(define fresh-count (ref int rs) (new 0))
(define captors-made (ref int rs) (new 0))
(define expanded (ref int rs) (new 0))
(define-type tags (listof (tupleof int string) acyclic))
(define form-tags (ref tags rs) (new nil))
(define-type seen-keys (listof (tupleof int int) acyclic))
(define keys-seen (ref seen-keys rs) (new nil))
(define module-prefix (ref string rs) (new ""))

;; A hash of `s`'s atoms and shape, as the Rust one's (`macros.rs`'s
;; `syn_hash`): a number by its value (a real by its text), a character by
;; its code, so `(check 1)` and `(check 2)` have keys apart (Kayak's
;; INCR_IMPED.md §5).
(define hash-p int 2147483647)
(define mix (->* (int int) int) (lambda (h x) (remainder (+ (* h 65599) x) hash-p)))
(define syn-hash (->* (syn) int)
  (lambda (s)
    (tagcase s
      (atom (d a b x)
        (cond ((symbol? d) (mix 1 (text-hash (§symbol->string d))))
              ((string? d) (mix 2 (text-hash d)))
              ((int? d) (mix 7 (modulo d hash-p)))
              ((f64? d) (mix 8 (text-hash (f64->string d))))
              ((char? d) (mix 9 (char->integer d)))
              ((bool? d) (mix 10 (if d 1 0)))
              ((keyword? d) (mix 11 (text-hash (§symbol->string (keyword->symbol d)))))
              ((utf8? d) (mix 13 (text-hash (utf8->string d))))
              ((bytevector? d) (bytes-hash d 0 12))
              (else 3)))
      (lst (xs d a b x) (syns-hash 4 xs))
      (dotted (xs t d a b x) (mix (syns-hash 5 xs) (syn-hash t)))
      (vec (xs d a b x) (syns-hash 6 xs)))))
;; `h` with bytevector `v`'s bytes from `i` mixed in, as `syn_hash`'s.
(define bytes-hash (->* (bytevector int int) int)
  (lambda (v i h)
    (if (< i (bytevector-length v))
        (bytes-hash v (+ i 1) (mix h (u8->int (bytevector-u8-ref v i))))
        h)))
(define text-hash (->* (string) int) (lambda (t) (remainder (string-hash t) hash-p)))
(define syns-hash (->* (int syns-a) int)
  (lambda (h xs) (if (null? xs) h (syns-hash (mix h (syn-hash (car xs))) (cdr xs)))))

;; Form `s` begun: its key, and its names counted from none.
(define form-begin! (->* (syn) unit)
  (lambda (s)
    (let* ((h (syn-hash s)) (n (seen-count h (get keys-seen))))
      (begin (set keys-seen (cons (tuple h (+ n 1)) (get keys-seen)))
             (set form-key (string-append (get module-prefix) (int->string h)
                                          (if (= n 0) "" (string-append "-" (int->string n)))))
             (set fresh-count 0)
             (set captors-made 0)
             (set expanded 0)
             (set form-tags nil)))))
(define seen-count (->* (int seen-keys) int)
  (lambda (h ks)
    (cond ((null? ks) 0)
          ((= h (extract (car ks) 1)) (extract (car ks) 2))
          (else (seen-count h (cdr ks))))))
;; The next name's tag, `K.N`.
(define fresh-tag (->* () string)
  (lambda ()
    (begin (set fresh-count (+ (get fresh-count) 1))
           (string-append (get form-key) "." (int->string (get fresh-count))))))
;; The next renamed binder's tag, counted apart.
(define captor-tag (->* () string)
  (lambda ()
    (begin (set captors-made (+ (get captors-made) 1))
           (string-append (get form-key) "." (int->string (get captors-made))))))

;; Expansion `made` begun: its tag, `K.N`, counted apart from the names'
;; (`macros.rs`'s `expansion_begun`), so that its aliases, `§~K.N:x`, are of
;; the form and the macros it uses alone.
(define expansion-begun! (->* (int) string)
  (lambda (made)
    (begin (set expanded (+ (get expanded) 1))
           (let ((t (string-append (get form-key) "." (int->string (get expanded)))))
             (begin (set form-tags (cons (tuple made t) (get form-tags))) t)))))
;; Expansion `made`'s tag, one of this form's; a template's check's (`made`
;; 0), `0`.
(define tag-of (->* (int) string) (lambda (made) (tag-in made (get form-tags))))
(define tag-in (->* (int tags) string)
  (lambda (made ts)
    (cond ((null? ts) "0")
          ((= made (extract (car ts) 1)) (extract (car ts) 2))
          (else (tag-in made (cdr ts))))))
;; Whether `c` may be in an expansion's tag: a form's key, `H`, `H-1`,
;; `m{F}mH` or `m{F}mmH`, and a count.
(define tag-char? (->* (char) bool)
  (lambda (c) (or (char-numeric? c) (char=? c #\.) (char=? c #\-) (char=? c #\m))))

;; What an explicit-renaming transformer gave, `s`, each name its `rename`
;; made (`§~:x`, the prelude's `%er-rename`) an alias of expansion `made`,
;; `§~K.N:x`: the transformer is given nothing of the expansion that calls
;; it, so what it gives is the same whatever expansion calls it, and the
;; expander makes its aliases, as a syntactic closure's are made where it is
;; opened. A quoted datum's too; a vector's left as it is. As
;; `procedural::tagged`.
(define tagged (->* (syn int) syn)
  (lambda (s made)
    (tagcase s
      (atom (d a b x)
        (if (symbol? d)
            (let ((n (tagged-name (§symbol->string d) 0 (tag-of made) "" #f)))
              (if (string=? n "") s (atom (§string->symbol n) a b x)))
            s))
      (lst (items d a b x)
        (let ((xs (tagged-each items made))) (lst xs (syn-datums xs) a b x)))
      (dotted (items tail d a b x)
        (let ((xs (tagged-each items made)) (t (tagged tail made)))
          (dotted xs t (datum-dotted (syn-datums xs) (syn->datum t)) a b x)))
      (vec (items d a b x) s))))
(define tagged-each (->* (syns-a int) syns-a)
  (lambda (xs made) (if (null? xs) nil (cons (tagged (car xs) made) (tagged-each (cdr xs) made)))))
;; Name `n` from `i`, each `§~:` at its start `§~TAG:`, after `out`; "" if it
;; has none (`any`). As `procedural::tagged_name`.
(define tagged-name (->* (string int string string bool) string)
  (lambda (n i tag out any)
    (let ((c (if (and (<= (+ i 2) (string-length n)) (string=? (substring n i (+ i 2)) "§~"))
                 (tag-end n (+ i 2))
                 -1)))
      (if (and (>= c 0) (< c (string-length n)) (char=? (string-ref n c) #\:))
          (let* ((t (substring n (+ i 2) c))
                 (seg (string-append "§~" (string-append (if (string=? t "") tag t) ":"))))
            (tagged-name n (+ c 1) tag (string-append out seg) (or any (string=? t ""))))
          (if any (string-append out (substring n i (string-length n))) "")))))
(define tag-end (->* (string int) int)
  (lambda (s i)
    (if (and (< i (string-length s)) (tag-char? (string-ref s i))) (tag-end s (+ i 1)) i)))

;; The prefix of the keys of the forms of the module file of key `key`
;; (`input:` or not): `m{F}m` for its own expansion, `m{F}mm` for the uses
;; an importer expands (`imported`), `F` a hash of the key as a string's
;; (`macros.rs`'s `file_prefix`): no two files' forms, nor a file's and an
;; importer's, have one key, nor so their expansions' tags, which their
;; definition environments are kept by.
(define file-prefix (->* (string bool) string)
  (lambda (key imported)
    (let* ((path (if (and (> (string-length key) 6) (string=? (substring key 0 6) "input:"))
                     (substring key 6 (string-length key))
                     key))
           (f (mix 2 (remainder (string-hash path) hash-p))))
      (string-append "m" (int->string f) (if imported "mm" "m")))))
;; The prefix of the keys of the uses an importer of an instance, `lib`, of a
;; file expands, of the file's, `prefix`: `m{F}mm{G}m`, `G` a hash of `lib`
;; as a symbol's, so that two instances' are apart (`instance_prefix`).
(define instance-prefix (->* (string symbol) string)
  (lambda (prefix lib)
    (string-append prefix (int->string (mix 1 (text-hash (§symbol->string lib)))) "m")))
;; A module file's forms begun, their keys of `prefix`: their own; what is
;; given back puts the program's back (`fresh-scope-end!`).
(define-type fresh-saved (tupleof string int int seen-keys string int tags))
(define fresh-scope-begin! (->* (string) fresh-saved)
  (lambda (prefix)
    (let ((s (tuple (get form-key) (get fresh-count) (get captors-made) (get keys-seen)
                    (get module-prefix) (get expanded) (get form-tags))))
      (begin (set keys-seen nil) (set module-prefix prefix) s))))
(define fresh-scope-end! (->* (fresh-saved) unit)
  (lambda (s)
    (begin (set form-key (extract s 1)) (set fresh-count (extract s 2))
           (set captors-made (extract s 3)) (set keys-seen (extract s 4))
           (set module-prefix (extract s 5)) (set expanded (extract s 6))
           (set form-tags (extract s 7)))))
;; An importer's expansions of a file's uses begun (`macros-imports.fx`'s
;; `define-file`): their keys of `prefix`, counted apart; the importer's
;; count and prefix given back, for `file-keys-end!`.
(define file-keys-begin! (->* (string) (tupleof seen-keys string))
  (lambda (prefix)
    (let ((s (tuple (get keys-seen) (get module-prefix))))
      (begin (set keys-seen nil) (set module-prefix prefix) s))))
(define file-keys-end! (->* ((tupleof seen-keys string)) unit)
  (lambda (s) (begin (set keys-seen (extract s 1)) (set module-prefix (extract s 2)))))
;; One use of the file's expanded as a form of its own: the form's state
;; before, for `use-end!`, which puts it back but for the keys counted.
(define use-begin! (->* () fresh-saved)
  (lambda ()
    (tuple (get form-key) (get fresh-count) (get captors-made) (get keys-seen)
           (get module-prefix) (get expanded) (get form-tags))))
(define use-end! (->* (fresh-saved) unit)
  (lambda (s)
    (begin (set form-key (extract s 1)) (set fresh-count (extract s 2))
           (set captors-made (extract s 3)) (set expanded (extract s 6))
           (set form-tags (extract s 7)))))
;; Module `m`, the name of an instance a file's macros are imported of,
;; which may be a path, `env::m` (`import-with-syntax` of one), at `a` to
;; `b`: as an expression, the path's `with`s, `(with env m)`; else the name
;; (`macros.rs`'s `module_named`).
(define module-named (->* (string int int) syn)
  (lambda (m a b)
    (let ((k (path-sep m)))
      (if (<= k 0)
          (atom (§string->symbol m) a b 0)
          (module-named-from m (atom (§string->symbol (substring m 0 k)) a b 0) (+ k 2) a b)))))
(define module-named-from (->* (string syn int int int) syn)
  (lambda (m out start a b)
    (let* ((k (string-search m "::" start)) (end (if (< k 0) (string-length m) k))
           (x (atom (§string->symbol (substring m start end)) a b 0))
           (items (list (atom 'with a b 0) out x))
           (w (lst items (syn-datums items) a b 0)))
      (if (< k 0) w (module-named-from m w (+ k 2) a b)))))
;; Where a path's first `::` is in `m`, -1 if it is no path (a name of the
;; expander's own, `%…` or `§…`, is none; `macros.rs`'s `path_named`).
(define path-sep (->* (string) int)
  (lambda (m)
    (if (and (> (string-length m) 0)
             (or (char=? (string-ref m 0) #\%) (char=? (string-ref m 0) #\§)))
        -1
        (string-search m "::" 0))))
;; The name a binder at a use would capture module `m` by (`module-named`):
;; a path's first (`macros.rs`'s `path_root`).
(define module-root (->* (symbol) symbol)
  (lambda (m)
    (let* ((s (§symbol->string m)) (k (path-sep s)))
      (if (<= k 0) m (§string->symbol (substring s 0 k))))))
;; The state a session keeps after a form, and puts back before the next.
(define seen-now (->* () seen-keys) (lambda () (get keys-seen)))
(define seen! (->* (seen-keys) unit) (lambda (ks) (set keys-seen ks)))
