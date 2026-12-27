;;; The eager reader, in FX-26.
;;;
;;; A port of `crates/fixpt-scheme/src/eager-reader.scm`, which says what it
;;; is and why: an R7RS reader fed one character at a time, suspending for
;;; the next with a composable continuation captured up to a prompt of its
;;; own, and saying where it is in continuation marks. The structure follows
;;; that file procedure for procedure, so the two can be read side by side;
;;; what differs is what the types make explicit.
;;;
;;; * **Regions.** A module file of the reader's regions
;;;   (`(module-parameters …)`), which whoever loads it gives: its own lists
;;;   and pairs are in `rs`, its prompt tag in `re`, its mark key in `rm`,
;;;   the lists it hands back in `rc`. Its control effects are on `re`, and
;;;   are never masked: a checkpoint is handed back to the caller. That is
;;;   what the licence in `docs/fx26.md` is about — every effect here is on
;;;   one of those regions, and the reader cannot name any other.
;;; * **Data.** What is read is a `syn`: a datum, or a list of `syn`s, with
;;;   where it starts and ends, in characters. `eager-state-syntax` gives
;;;   those; `eager-state-data`, and the marks, give plain `datum`s, opaque
;;;   Scheme data, made from them. The cursor and the state are pairs with a
;;;   declared type each. A reading procedure returns a `result`: the datum
;;;   and the cursor after it, in a pair (no `values`).
;;;
;;; It reads Scheme, from `eager-start`, or FX-26's own lexical syntax, from
;;; `eager-start-fx26` (a program's: no name with `§`, `TODO.md` §366) or
;;; `eager-start-fx26-own` (the front end's own texts, as `read-text-at` told).
;;;
;;; The procedures a caller uses keep the Scheme version's names and
;;; meanings — `eager-start`, `eager-feed`, `eager-status`,
;;; `eager-state-position`, `eager-state-message`, `eager-state-data`,
;;; `eager-context`, `eager-hole-closers` — so the same tests drive both
;;; (lowered, each is the Scheme global `fx:<name>`).

;;; ------------------------------------------------------------------ types

;; The reader's regions: its data, its prompt tag, its mark key, and the
;; lists it hands back. It touches no other (`licence.rs`), which is what
;; licenses running it on every keystroke.
(module-parameters ((rs region) (re region) (rm region) (rc region)))
;; Its types, made at its regions (`eager-reader-types.fx`), and its states
;; (`eager-reader-states.fx`), and the names it uses of them.
(define reader-types ((proj (load-module "fx26:eager-reader-types.fx") rs re rm rc)))
(import reader-types atom lst dotted vec
        (type chars data syn syns context closers)
        (effect own-data marks parsing reads inspects reading in-context asks))
(define reader-states ((proj (load-module "fx26:eager-reader-states.fx") rs re rm rc)))
(import reader-states (type cursor cursors result word atom-in state-rest state cont))
(define reader-chars ((proj (load-module "fx26:eager-reader-chars.fx") rs re rm rc)))
(import reader-chars char-string delimiter? number-start? hex-digit? either? blank? acc->string
        in-text? escape-code)
(define syn-module ((proj (load-module "fx26:syn.fx") rs re rm rc)))
(import syn-module syn->datum)

(define syns->data (->* (syns) data)
  (lambda (xs) (if (null? xs) nil (cons (syn->datum (car xs)) (syns->data (cdr xs))))))

(define eager-tag (prompt-tag state state (maxeff parsing spin) re) (make-continuation-prompt-tag))
(define eager-key (mark-key datum rm) (make-continuation-mark-key))

;; Which dialect is being read: #f for Scheme, #t for FX-26 (the profile
;; `fixpt_read::SyntaxProfile::FX26`, which differs in two places: `#u` alone
;; is the unit value, and `[` and `]` are reserved). A mark rather than an
;; argument: it is set once, around the whole parse, and a checkpoint carries
;; it along, since the marks of a captured continuation are part of it.
(define dialect-key (mark-key bool rm) (make-continuation-mark-key))
(define fx26? (->* () bool) (lambda () (first-mark dialect-key #f)))
;; Whether names with `§` read: in Scheme's text, and the front end's own.
(define own-key (mark-key bool rm) (make-continuation-mark-key))
(define own-names? (->* () bool) (lambda () (or (not (fx26?)) (first-mark own-key #f))))

;;; ------------------------------------------------------------- the states

(define make-state (->* (bool (listof cont acyclic) int syns string) state)
  (lambda (need ks pos data message) (cons need (cons ks (cons pos (cons data message))))))
;; The state that waits for a character, to go on in `k`.
(define waiting (->* (cont int syns) state)
  (lambda (k pos data) (make-state #t (cons k nil) pos data "")))
(define state-need? (->* (state) bool) (lambda (st) (car st)))
(define state-ks (->* (state) (listof cont acyclic)) (lambda (st) (car (cdr st))))
(define state-position (->* (state) int) (lambda (st) (car (cdr (cdr st)))))
(define state-data (->* (state) syns) (lambda (st) (car (cdr (cdr (cdr st))))))
(define state-message (->* (state) string) (lambda (st) (cdr (cdr (cdr (cdr st))))))

;; Input given ahead (`eager-feed-string`): a string, and where in it the
;; next character is. While there is some, the reader takes its characters
;; from here and runs on; only when there is none left does it suspend.
;; The one thing kept in a variable, as in the Scheme reader, and only
;; while a feed runs, so that states stay values.
(define ahead-text (ref string rs) (new ""))
(define ahead-at (ref int rs) (new 0))
;; Where the text given ahead starts, as the reader counts positions (its
;; first character's), or -1 when there is none: each feed changes it (a
;; later text starts later), so an atom read while it stays the same is all
;; in one text, and is taken from it whole (`read-atom-from`).
(define ahead-origin (ref int rs) (new -1))
;; The next character: the next one given ahead, or, if there is none,
;; suspend for it.
(define next-char (->* (int syns) char)
  (lambda (pos data)
    (let ((i (get ahead-at)) (text (get ahead-text)))
      (if (< i (string-length text))
          (begin (set ahead-at (+ i 1)) (string-ref text i))
          (call-with-composable-continuation
           (lambda (k) (abort-current-continuation eager-tag (waiting k pos data)))
           eager-tag)))))

(define eager-run (->* ((subr reading () state)) state)
  (lambda (thunk) (prompt eager-tag (thunk) (lambda (st) st))))

;;; ------------------------------------------------------------ the cursors

(define make-cursor (->* (chars int syns (listof cursor acyclic)) cursor)
  (lambda (look pos data pending) (cons look (cons pos (cons data pending)))))
(define cur-look (->* (cursor) chars) (lambda (cur) (car cur)))
(define cur-char (->* (cursor) char) (lambda (cur) (car (car cur))))
(define cur-pos (->* (cursor) int) (lambda (cur) (car (cdr cur))))
(define cur-data (->* (cursor) syns) (lambda (cur) (car (cdr (cdr cur)))))
(define cur-pending (->* (cursor) cursors) (lambda (cur) (cdr (cdr (cdr cur)))))
(define hash-pending? (->* (cursor) bool) (lambda (cur) (not (null? (cur-pending cur)))))
;; An atom `d` read from `start` to `cur`, and `cur`.
;; Unit, what `#u` reads as: not written `#u`, so that this file reads as
;; Scheme too, which has none (`tests/eager.rs` reads it so beside the
;; Scheme reader's).
(define unit-datum unit (assert #t))
(define atom-at (->* (datum int cursor) result)
  (lambda (d start cur) (cons (atom d start (cur-pos cur) 0) cur)))
;; A cursor with `c` in hand at `pos`: what a loop that reads characters
;; itself, keeping only the last and where it is, makes when it is done,
;; one for a token rather than one for each character.
(define cursor-at (->* (char int syns) cursor)
  (lambda (c pos data) (make-cursor (cons c nil) pos data nil)))
;; The cursor at the character after `pos`, read.
(define next-at (->* (int syns) cursor)
  (lambda (pos data) (cursor-at (next-char (+ pos 1) data) (+ pos 1) data)))
(define advance (->* (cursor) cursor)
  (lambda (cur)
    (let ((pos (+ (cur-pos cur) 1)) (data (cur-data cur)))
      (cursor-at (next-char pos data) pos data))))

(define consumed (->* (cursor) cursor)
  (lambda (cur) (make-cursor nil (+ (cur-pos cur) 1) (cur-data cur) nil)))

(define need (->* (cursor) cursor)
  (lambda (cur)
    (if (null? (cur-look cur))
        (cursor-at (next-char (cur-pos cur) (cur-data cur)) (cur-pos cur) (cur-data cur))
        cur)))
;; The characters of `text` from `i` to `j`, newest first: an atom's so far,
;; listed once it cannot be taken whole.
(define chars-back (->* (string int int) chars)
  (lambda (text i j) (the chars (reverse (the chars (string->list (substring text i j)))))))
;; Past whitespace, the character at `pos` one: the cursor at the first
;; that is not.
(define skip-white (->* (int syns) cursor)
  (lambda (pos data)
    (let ((c (next-char (+ pos 1) data)))
      (if (char-whitespace? c) (skip-white (+ pos 1) data) (cursor-at c (+ pos 1) data)))))

(define fail-at (->* (cursor int string) void)
  (lambda (cur pos message)
    (abort-current-continuation eager-tag (make-state #f nil pos (cur-data cur) message))))
(define fail (->* (cursor string) void)
  (lambda (cur message) (fail-at cur (cur-pos cur) message)))

;;; ------------------------------------------------------------------ marks
;;; Each construct marks what it is reading, as data: `(list start close
;;; items)` and the rest, as the Scheme version's marks are.

(define marking (poly ((t type)) (->* (datum (subr reading () t)) t))
  (lambda (what body) (with-mark eager-key what body)))

(define no-data datum nil)
;; A datum list of two, three or four.
(define datum-list2 (->* (datum datum) datum)
  (lambda (a b) (cons a (cons b no-data))))
(define datum-list3 (->* (datum datum datum) datum)
  (lambda (a b c) (cons a (datum-list2 b c))))
(define datum-list4 (->* (datum datum datum datum) datum)
  (lambda (a b c d) (cons a (datum-list3 b c d))))
(define entry (->* (datum int) datum)
  (lambda (name start) (datum-list2 name start)))
(define top-entry (->* () datum)
  (lambda () (cons 'top no-data)))
(define abbrev-entry (->* (int string) datum)
  (lambda (start name) (datum-list3 'abbrev start (string->symbol name))))
;; A list's mark: its items so far, newest first, as a datum the reader
;; builds a pair at a time as it reads them, not copied at each.
(define list-entry (->* (datum int char datum) datum)
  (lambda (name start close items)
    (datum-list4 name start close items)))
;; `items`, newest first, in order, onto `done`.
(define datum-reverse-onto (->* (datum datum) datum)
  (lambda (items done)
    (if (null? items)
        done
        (datum-reverse-onto (cdr items) (cons (car items) done)))))
;; The marks' names, interned once.
(define m-comment datum 'comment)
(define m-block-comment datum 'block-comment)
(define m-string datum 'string)
(define m-char datum 'char)
(define m-atom datum 'atom)
(define m-symbol datum 'symbol)
(define m-datum-comment datum 'datum-comment)
(define m-hash datum 'hash)
(define m-list datum 'list)
(define m-dotted datum 'dotted)

;;; -------------------------------------------------------------- strings

;; Feed one character to a waiting state, giving the next state.
(define eager-feed (->* (state char) state)
  (lambda (st ch)
    (if (state-need? st)
        (begin (set ahead-text "") (set ahead-at 0)
               (set ahead-origin -1)
               (eager-run (lambda () ((car (state-ks st)) ch))))
        st)))
;; The same as feeding each of `text`'s characters in turn, but the reader
;; suspends only when it has read them all, not after each: for text that
;; is all there, such as a file's.
(define eager-feed-string (->* (state string) state)
  (lambda (st text)
    (if (or (not (state-need? st)) (= (string-length text) 0))
        st
        (begin
          (set ahead-text text)
          (set ahead-at 1)
          (set ahead-origin (state-position st))
          (let ((after (eager-run (lambda () ((car (state-ks st)) (string-ref text 0))))))
            (begin (set ahead-text "") (set ahead-at 0) (set ahead-origin -1) after))))))

(define eager-state-kind (->* (state) datum)
  (lambda (st) (if (state-need? st) 'need 'error)))
(define eager-state-position (->* (state) int) (lambda (st) (state-position st)))
(define eager-state-message (->* (state) string) (lambda (st) (state-message st)))
;; The complete top-level data read so far, in order.
(define eager-state-data (->* (state) data)
  (lambda (st) (syns->data (the syns (reverse (state-data st))))))
;; The same, with where each piece is.
(define eager-state-syntax (->* (state) syns)
  (lambda (st) (the syns (reverse (state-data st)))))
;; What the suspended parse is in the middle of, innermost first.
(define eager-context (->* (state) context)
  (lambda (st)
    (if (state-need? st)
        (marks-of (car (state-ks st)) eager-key)
        nil)))

(define entry-name (->* (datum) string)
  (lambda (e)
    (typecase (car e)
      (symbol s (symbol->string s))
      (else x (error "an entry is named by a symbol")))))
(define entry-ref (->* (datum int) datum)
  (lambda (e i) (if (= i 0) (car e) (entry-ref (cdr e) (- i 1)))))

(define settled? (->* (context) bool)
  (lambda (ctx)
    (or (null? ctx)
        (and (either? (entry-name (car ctx)) "top" "comment")
             (settled? (cdr ctx))))))
;; `complete`, `incomplete` or `error`.
(define eager-status (->* (state) symbol)
  (lambda (st)
    (cond ((not (state-need? st)) 'error)
          ((settled? (the context (eager-context st))) 'complete)
          (else 'incomplete))))

;; `help` and `?`: what a `,help` hole may say.
(define help-name? (->* (string) bool) (lambda (n) (either? n "help" "?")))
(define hole? (->* (datum) bool)
  (lambda (d)
    (and (pair? d)
         (symbol? (car d))
         (string=? (symbol->string (car d)) "unquote")
         (pair? (cdr d))
         (symbol? (car (cdr d)))
         (help-name? (symbol->string (car (cdr d))))
         (null? (cdr (cdr d))))))

(define closing (->* (context closers) datum)
  (lambda (ctx acc)
    (if (null? ctx)
        #f
        (let ((n (entry-name (car ctx))))
          (cond ((string=? n "top") (list->string (the closers (reverse acc))))
                ((either? n "list" "dotted")
                 (typecase (entry-ref (car ctx) 2)
                   (char c (closing (cdr ctx) (cons c acc)))
                   (else x #f)))
                ((string=? n "hash") (closing (cdr ctx) acc))
                (else #f))))))

;; Whether the newest item a list's mark `e` holds is a `,help` hole.
(define ends-in-hole? (->* (datum) bool)
  (lambda (e)
    (let ((items (entry-ref e 3))) (and (pair? items) (hole? (car items))))))

;; If the newest thing read in the innermost open list is a `,help` hole,
;; the characters that would close every open list; otherwise #f.
(define eager-hole-closers (->* (state) datum)
  (lambda (st)
    (let ((ctx (the context (eager-context st))))
      (if (and (not (null? ctx)) (string=? (entry-name (car ctx)) "list") (ends-in-hole? (car ctx)))
          (closing ctx nil)
          #f))))

(define line-comment (->* (cursor) cursor)
  (lambda (cur)
    (marking (entry m-comment (cur-pos cur))
      (lambda ()
        (let ((data (cur-data cur)))
          (letrec ((loop (subr reading (char int) cursor)
                     (lambda (c pos)
                       (if (char=? c #\newline)
                           (make-cursor nil (+ pos 1) data nil)
                           (loop (next-char (+ pos 1) data) (+ pos 1))))))
            (loop (next-char (+ (cur-pos cur) 1) data) (+ (cur-pos cur) 1))))))))

;; `#| … |#`, nesting.
(define block-comment (->* (cursor int int) cursor)
  (lambda (cur start depth)
    (marking (entry m-block-comment start)
      (lambda ()
        (let ((c (cur-char cur)))
          (case c ((#\|)
                   (let ((next (advance cur)))
                     (if (char=? (cur-char next) #\#)
                         (if (= depth 1)
                             (consumed next)
                             (block-comment (advance next) start (- depth 1)))
                         (block-comment next start depth))))
                  ((#\#)
                   (let ((next (advance cur)))
                     (if (char=? (cur-char next) #\|)
                         (block-comment (advance next) start (+ depth 1))
                         (block-comment next start depth))))
                  (else (block-comment (advance cur) start depth))))))))

;;; ----------------------------------------------------------------- strings

(define byte-text-message string
  "a byte string's characters are ASCII: `\\xHH;` for another byte")
(define byte-escape-message string "a byte string's `\\x` escape is at most `FF`")
;; The codes of characters `acc`, newest first, oldest first onto `out`: a
;; datum list in the order read.
(define char-codes (->* (chars datum) datum)
  (lambda (acc out)
    (if (null? acc) out (char-codes (cdr acc) (cons (char->integer (car acc)) out)))))
;; A string, or, `bytes`, `#u8"…"`'s bytevector: each character ASCII, one
;; byte, and `\xHH;` any one byte, as the Rust reader's `read_quoted`.
(define read-string (->* (cursor int bool) result)
  (lambda (cur start bytes)
    (marking (entry m-string start)
      (lambda ()
        (let ((data (cur-data cur)))
          (letrec (;; The character `c` at `pos` in hand, the next read here:
                   ;; a cursor only for an escape, or at the end.
                   (run (subr reading (char int chars) result)
                     (lambda (c pos acc)
                       (case c ((#\")
                                (let ((d (if bytes
                                             (datum-list->bytevector (char-codes acc nil))
                                             (acc->string acc))))
                                  (cons (atom d start (+ pos 1) 0)
                                        (make-cursor nil (+ pos 1) data nil))))
                               ((#\\) (escape (next-at pos data) acc))
                               (else
                                (if (and bytes (> (char->integer c) 127))
                                    (fail-at (make-cursor nil pos data nil) pos byte-text-message)
                                    (run (next-char (+ pos 1) data) (+ pos 1) (cons c acc)))))))
                   (loop (subr reading (cursor chars) result)
                     (lambda (cur acc) (run (cur-char cur) (cur-pos cur) acc)))
                   (escape (subr reading (cursor chars) result)
                     (lambda (cur acc)
                       (let* ((e (cur-char cur)) (code (escape-code e)))
                         (cond ((>= code 0) (loop (advance cur) (cons (integer->char code) acc)))
                               ((char-in? e "xX") (hex (advance cur) acc nil (- (cur-pos cur) 1)))
                               ((or (char=? e #\newline) (blank? e))
                                (gap (advance cur) acc e (char=? e #\newline)))
                               ((and bytes (> (char->integer e) 127)) (fail cur byte-text-message))
                               (else (loop (advance cur) (cons e acc)))))))
                   ;; `\x` at `at`, its digits so far `digits`.
                   (hex (subr reading (cursor chars chars int) result)
                     (lambda (cur acc digits at)
                       (let ((h (cur-char cur)))
                         (cond ((char=? h #\;)
                                (let ((n (parse-nat (acc->string digits) 16)))
                                  (cond ((< n 0) (fail cur "bad `\\x` escape"))
                                        ((and bytes (> n 255))
                                         (fail-at cur at byte-escape-message))
                                        (else (loop (advance cur) (cons (integer->char n) acc))))))
                               ((hex-digit? h) (hex (advance cur) acc (cons h digits) at))
                               (else (fail cur "expected `;` after `\\x` escape"))))))
                   ;; A backslash before a line break: the break and the
                   ;; blanks around it vanish. Before blanks alone, it is
                   ;; the character itself.
                   (gap (subr reading (cursor chars char bool) result)
                     (lambda (cur acc e seen-newline)
                       (let ((g (cur-char cur)))
                         (cond ((and (char=? g #\newline) (not seen-newline))
                                (gap (advance cur) acc e #t))
                               ((blank? g) (gap (advance cur) acc e seen-newline))
                               (seen-newline (loop cur acc))
                               (else (loop cur (cons e acc))))))))
            (loop cur nil)))))))

;; A proper list of exact integers in 0..=255.
(define bytes? (->* (datum) bool)
  (lambda (d)
    (or (null? d)
        (and (pair? d) (datum-byte? (car d)) (bytes? (cdr d))))))

;; The characters up to the next delimiter.
(define read-word (->* (cursor) word)
  (lambda (cur)
    (letrec ((loop (subr reading (cursor chars) word)
               (lambda (cur acc)
                 (if (delimiter? (cur-char cur))
                     (cons (acc->string acc) cur)
                     (loop (advance cur) (cons (cur-char cur) acc))))))
      (loop cur nil))))

;; The character a name stands for, as a code, or -1.
(define char-name (->* (string) int)
  (lambda (n)
    (case n (("space") 32)
            (("newline" "linefeed" "nl") 10)
            (("tab") 9)
            (("return") 13)
            (("null" "nul") 0)
            (("alarm") 7)
            (("backspace") 8)
            (("delete" "rubout") 127)
            (("escape" "altmode" "esc") 27)
            (else -1))))
;; The error that `#\name` is a `what` character name.
(define char-name-fail (->* (cursor int string string) void)
  (lambda (cur start what name)
    (fail-at cur start (string-append what " character name `#\\" name "`"))))

;; `#\c`, `#\space`, `#\x41`. The first character is taken whatever it is,
;; and anything after it up to a delimiter makes a name.
(define read-char (->* (cursor int) result)
  (lambda (cur start)
    (marking (entry m-char start)
      (lambda ()
        (let* ((first (cur-char cur)) (w (read-word (advance cur))) (rest (car w)) (cur (cdr w)))
          (if (string=? rest "")
              (atom-at first start cur)
              (let* ((name (string-append (char-string first) rest))
                     (lower (string-downcase name))
                     (named (char-name lower)))
                (cond ((>= named 0) (atom-at (integer->char named) start cur))
                      ((and (char=? (string-ref lower 0) #\x) (> (string-length lower) 1))
                       (let ((n (parse-nat (substring lower 1 (string-length lower)) 16)))
                         (if (>= n 0)
                             (atom-at (integer->char n) start cur)
                             (char-name-fail cur start "bad" name))))
                      (else (char-name-fail cur start "unknown" name))))))))))

;;; ------------------------------------------------------------------- atoms
;;; A symbol or a number: which one can only be decided once the whole token
;;; is in hand. `prefix` is text already consumed as part of it (`.` or `#`).

;; The atom's characters from its start to `pos`, newest first, from the
;; text given ahead.
(define atom-so-far (->* (atom-in int) chars)
  (lambda (in pos)
    (let ((origin (extract in origin)))
      (chars-back (extract in text) (- (extract in start) origin) (- pos origin)))))
;; What an atom's loop has listed up to `pos`, in `mode` (`atom-loop`).
(define atom-listed (->* (atom-in int chars int) chars)
  (lambda (in pos acc mode) (if (= mode 0) (atom-so-far in pos) acc)))
;; The atom's text, up to `pos`.
(define atom-text (->* (atom-in int chars int) string)
  (lambda (in pos acc mode)
    (if (= mode 0)
        (let ((origin (extract in origin)))
          (substring (extract in text) (- (extract in start) origin) (- pos origin)))
        (acc->string acc))))
;; The number `text` reads as, if it may be one and is not escaped; else none.
(define as-number (->* (string bool) data)
  (lambda (text escaped)
    (if (or escaped (not (number-start? (string-ref text 0)))) nil (parse-number text 10))))
;; Whether `word` is `p` then `n`, `n` a name: neither empty nor a number,
;; and no `|` or `\` in it (`%toplevel:n`, `%fx::n`).
(define qualified-by? (->* (string string) bool)
  (lambda (word p)
    (let ((k (string-length word)) (j (string-length p)))
      (and (> k j) (string=? (substring word 0 j) p)
           (let ((n (substring word j k)))
             (and (null? (as-number n #f)) (plain-name? n 0)))))))
;; Whether `n` from `i` on has no `|` and no `\`, and does not start with
;; `§` (but in the front end's own text, `own-names?`).
(define plain-name? (->* (string int) bool)
  (lambda (n i)
    (cond ((= i (string-length n)) #t)
          ((or (char=? (string-ref n i) #\|) (char=? (string-ref n i) #\\)) #f)
          ((and (= i 0) (char=? (string-ref n i) #\§) (not (own-names?))) #f)
          (else (plain-name? n (+ i 1))))))
;; The atom that ends as `text`, `c` in hand at `cur`: a symbol, or a number.
(define atom-finish (->* (atom-in cursor string bool char) result)
  (lambda (in cur text escaped c)
    (if (and (string=? text "") (not escaped))
        (fail cur (string-append "unexpected `" (char-string c) "`"))
        (let ((n (as-number text escaped)))
          ;; A name held as `fixpt_read::Reader::held_name` holds it (`TODO.md`
          ;; §366): its first character bare, as its text is in the front end's
          ;; own text, and refused if `§` in a program's; else as `string->symbol`
          ;; holds a program's name.
          (cond ((and (null? n) (extract in lead) (own-names?))
                 (atom-at (§string->symbol text) (extract in start) cur))
                ((and (null? n) (extract in lead) (char=? (string-ref text 0) #\§))
                 (fail cur (string-append "`§` is kept for the front end's own names: a program's"
                                          " name starting with it is written `|§…|`")))
                ((null? n) (atom-at (string->symbol text) (extract in start) cur))
                ((not (or (int? (car n)) (f64? (car n)))) ; a ratio, as Rust's (`TODO.md` §320)
                 (fail cur (string-append "`" text "` is an exact ratio: FX-26 has none")))
                (else (atom-at (car n) (extract in start) cur)))))))

(define-rec
  ;; Each has the character `c` at `pos` in hand, and reads the next itself.
  ;; `mode`: 0, taken whole at the end; 1, listed in `acc`, newest first; 2,
  ;; listed, with an escape.
  (atom-loop (->* (atom-in char int chars int) result)
    (lambda (in c pos acc mode)
      (let ((data (extract in data)))
        (cond ((and (= mode 0) (not (= (get ahead-origin) (extract in origin))))
               ;; Fed anew: listed from here on.
               (atom-loop in c pos (atom-so-far in pos) 1))
              ((char=? c #\|)
               (atom-bar in (next-char (+ pos 1) data) (+ pos 1) (atom-listed in pos acc mode)))
              ((char=? c #\\)
               (let* ((acc (atom-listed in pos acc mode)) (e (next-char (+ pos 1) data)))
                 (atom-loop in (next-char (+ pos 2) data) (+ pos 2) (cons e acc) 2)))
              ((delimiter? c)
               (atom-finish in (cursor-at c pos data) (atom-text in pos acc mode) (= mode 2) c))
              (else
               (let ((acc (if (= mode 0) acc (the chars (cons c acc)))))
                 (atom-loop in (next-char (+ pos 1) data) (+ pos 1) acc mode)))))))
  ;; Inside `|…|`.
  (atom-bar (->* (atom-in char int chars) result)
    (lambda (in b pos acc)
      (marking (entry m-symbol (extract in start))
        (lambda ()
          (let ((data (extract in data)))
            (case b ((#\|) (atom-loop in (next-char (+ pos 1) data) (+ pos 1) acc 2))
                    ((#\\)
                     ;; A string's escapes, but for a line's break: `\n`,
                     ;; `\xHH;`, and `\c` any other `c` itself.
                     (let* ((e (next-char (+ pos 1) data)) (code (escape-code e)))
                       (cond ((>= code 0)
                              (atom-bar in (next-char (+ pos 2) data) (+ pos 2)
                                        (cons (integer->char code) acc)))
                             ((char-in? e "xX") (atom-hex in (+ pos 2) nil acc))
                             (else
                              (atom-bar in (next-char (+ pos 2) data) (+ pos 2) (cons e acc))))))
                    (else (atom-bar in (next-char (+ pos 1) data) (+ pos 1) (cons b acc)))))))))
  ;; Inside `|…|`, `\x` read, its digits so far `digits`, at `pos` the next.
  (atom-hex (->* (atom-in int chars chars) result)
    (lambda (in pos digits acc)
      (let* ((data (extract in data)) (h (next-char pos data)))
        (cond ((char=? h #\;)
               (let ((n (parse-nat (acc->string digits) 16)))
                 (if (< n 0)
                     (fail (cursor-at h pos data) "bad `\\x` escape")
                     (atom-bar in (next-char (+ pos 1) data) (+ pos 1)
                               (cons (integer->char n) acc)))))
              ((hex-digit? h) (atom-hex in (+ pos 1) (cons h digits) acc))
              (else (fail (cursor-at h pos data) "expected `;` after `\\x` escape")))))))

(define read-atom-from (->* (cursor int string) result)
  (lambda (cur start prefix)
    (marking (entry m-atom start)
      (lambda ()
        (let* ((text (get ahead-text)) (origin (get ahead-origin))
               ;; Whether its first character is written bare (`TODO.md` §366).
               (lead (or (not (string=? prefix ""))
                         (not (or (char=? (cur-char cur) #\|) (char=? (cur-char cur) #\\)))))
               (in (product (start start) (data (cur-data cur)) (text text) (origin origin)
                            (lead lead)))
               (given (chars-back prefix 0 (string-length prefix))))
          (if (and (string=? prefix "") (in-text? (- start origin) text))
              (atom-loop in (cur-char cur) (cur-pos cur) nil 0)
              (atom-loop in (cur-char cur) (cur-pos cur) given 1)))))))
;;; ------------------------------------------------------ lists, and errors

;; A list read: its items (newest first) `syns` and `items-d`, closed at
;; `cur`.
(define closed-list (->* (syns datum int cursor) result)
  (lambda (syns items-d start cur)
    (cons (lst (the syns (reverse syns))
               (datum-reverse-onto items-d no-data)
               start
               (+ (cur-pos cur) 1) 0)
          (consumed cur))))
;; A dotted list read: its items (newest first) `syns` and `items`, and its
;; tail `r`'s, closed at `cur`.
(define closed-dotted (->* (syns result data int cursor) result)
  (lambda (syns r items start cur)
    (cons (dotted (the syns (reverse syns))
                  (car r)
                  (datum-dotted (the data (reverse items)) (syn->datum (car r)))
                  start
                  (+ (cur-pos cur) 1) 0)
          (consumed cur))))
;; Whether `cur` is at `close`, not at a `#` whose datum is pending.
(define closes? (->* (cursor char) bool)
  (lambda (cur close) (and (not (hash-pending? cur)) (char=? (cur-char cur) close))))
;; The error that `close` was expected: `what` says what came instead.
(define fail-expected (->* (cursor char string) void)
  (lambda (cur close what) (fail cur (string-append "expected `" (char-string close) what))))
;; What was found instead of it, `c`.
(define found-instead (->* (char) string)
  (lambda (c) (string-append "` but found `" (char-string c) "`")))
;; That `c` closes nothing.
(define unbalanced-message (->* (char) string)
  (lambda (c) (string-append "unbalanced `" (char-string c) "`")))
;; That `c` is reserved in FX-26.
(define reserved-message (->* (char) string)
  (lambda (c) (string-append "`" (char-string c) "` is reserved: it has no meaning yet")))
;; The error of unknown `#` syntax, `#what`, at `start`.
(define unknown-hash (->* (cursor int string) void)
  (lambda (cur start what) (fail-at cur start (string-append "unknown `#` syntax: `#" what "`"))))
(define bytes-message string "bytevector elements must be exact integers in 0..=255")
(define tag-message string "a tagged literal's tag is letters, digits and `-`, at least one: `#")
;; Whether `s`'s characters from `i` are a tag's: ASCII letters, digits and `-`.
(define tag-chars? (->* (string int) bool)
  (lambda (s i)
    (or (= i (string-length s))
        (let ((k (char->integer (string-ref s i))))
          (and (or (and (>= k 48) (<= k 57)) (and (>= k 65) (<= k 90))
                   (and (>= k 97) (<= k 122)) (= k 45))
               (tag-chars? s (+ i 1)))))))

;; FX-26's `#%fx`, the module of the standard bindings, or `#%toplevel`,
;; the top level's, `cur` at the `%`; `#%toplevel:n`, the top level's `n`,
;; or `#%fx::n`, `#%fx`'s `n`, a kernel's form at a head (`TODO.md` §341),
;; each a name written plain (`qualified-by?`); no other `#%` spelling.
(define read-fx-module (->* (cursor int) result)
  (lambda (cur start)
    (let* ((w (read-word cur)) (word (car w)))
      (if (or (string=? word "%fx") (string=? word "%toplevel") (qualified-by? word "%toplevel:")
              (qualified-by? word "%fx::"))
          (atom-at (§string->symbol (string-append "#" (held-qualified word))) start (cdr w))
          (unknown-hash (cdr w) start word)))))
;; `word`, its name after `%toplevel:` or `%fx::` held as a name is
;; (`TODO.md` §366; the reader written in Rust's `#%` names).
(define held-qualified (->* (string) string)
  (lambda (word)
    (cond ((own-names?) word)
          ((qualified-by? word "%toplevel:") (string-append "%toplevel:" (held-after word 10)))
          ((qualified-by? word "%fx::") (string-append "%fx::" (held-after word 5)))
          (else word))))
;; The name in `word` from `k` on, held as a program's (`fixpt_read::ordinary_text`).
(define held-after (->* (string int) string)
  (lambda (word k) (§symbol->string (string->symbol (substring word k (string-length word))))))
;; FX-26's `#:name`, a keyword, `cur` at the name: a symbol's, read as one
;; is, and nothing else.
(define read-keyword (->* (cursor int) result)
  (lambda (cur start)
    (if (delimiter? (cur-char cur))
        (fail-at cur start "`#:` names nothing: a keyword is `#:name`")
        (let ((r (read-atom-from cur (cur-pos cur) "")))
          (tagcase (car r)
            (atom (d a b xpn)
              (if (symbol? d)
                  (cons (atom (symbol->keyword d) start b 0) (cdr r))
                  (fail-at (cdr r) start "a keyword's name is a symbol's: `#:name`")))
            (else x (fail-at (cdr r) start "a keyword's name is a symbol's: `#:name`")))))))
;; `#t`, `#true`, `#f` or `#false`, `cur` at the letter.
(define read-bool (->* (cursor int) result)
  (lambda (cur start)
    (let* ((w (read-word cur)) (word (car w)) (lower (string-downcase word)))
      (cond ((either? lower "t" "true") (atom-at #t start (cdr w)))
            ((either? lower "f" "false") (atom-at #f start (cdr w)))
            (else (unknown-hash (cdr w) start word))))))

;;; -------------------------------------------------------------- atmosphere

(define-rec
  (skip-atmosphere (->* (cursor) cursor)
    (lambda (cur)
      (let* ((cur (need cur)) (c (cur-char cur)))
        (cond ((char-whitespace? c) (skip-atmosphere (skip-white (cur-pos cur) (cur-data cur))))
              ((char=? c #\;) (skip-atmosphere (line-comment cur)))
              ((char=? c #\#)
               (let* ((start (cur-pos cur)) (next (advance cur)) (d (cur-char next)))
                 (case d ((#\|) (skip-atmosphere (block-comment (advance next) start 1)))
                         ((#\;)
                          (skip-atmosphere
                           (marking (entry m-datum-comment start)
                             (lambda () (cdr (read-datum (skip-atmosphere (advance next))))))))
                         ;; Not atmosphere after all: the datum reader takes up
                         ;; the `#` and what follows it.
                         (else (make-cursor (cons #\# nil) start (cur-data cur) (cons next nil))))))
              (else cur)))))
  ;;; ------------------------------------------------------------------ datum
  (read-datum (->* (cursor) result)
    (lambda (cur)
      (let ((cur (need cur)))
        (if (hash-pending? cur)
            (read-hash (cur-pos cur) (car (cur-pending cur)))
            (let ((c (cur-char cur)) (start (cur-pos cur)))
              (cond ((char=? c #\() (read-list (advance cur) start #\)))
                    ((and (char-in? c "[]") (fx26?))
                     (fail cur (reserved-message c)))
                    ((char=? c #\[) (read-list (advance cur) start #\]))
                    ((char-in? c ")]") (fail cur (unbalanced-message c)))
                    ((char=? c #\") (read-string (advance cur) start #f))
                    ((char=? c #\#) (read-hash start (advance cur)))
                    ((char=? c #\') (read-abbrev (advance cur) start "quote"))
                    ((char=? c #\`) (read-abbrev (advance cur) start "quasiquote"))
                    ((char=? c #\,)
                     (let ((next (advance cur)))
                       (if (char=? (cur-char next) #\@)
                           (read-abbrev (advance next) start "unquote-splicing")
                           (read-abbrev next start "unquote"))))
                    (else (read-atom-from cur start ""))))))))
  (read-abbrev (->* (cursor int string) result)
    (lambda (cur start name)
      (marking (abbrev-entry start name)
        (lambda ()
          (let ((r (read-datum (skip-atmosphere cur))))
            (cons (lst (the syns (list (atom (string->symbol name) start (+ start 1) 0) (car r)))
                       (datum-list2 (string->symbol name) (syn->datum (car r)))
                       start
                       (cur-pos (cdr r)) 0)
                  (cdr r)))))))
  (read-list (->* (cursor int char) result)
    (lambda (cur start close)
      (letrec ((loop (subr reading (cursor data datum syns) result)
                 (lambda (cur items items-d syns)
                   ;; In tail position, so the mark is replaced each time
                   ;; round: it always says what has been read so far.
                   (marking (list-entry m-list start close items-d)
                     (lambda ()
                       (let* ((cur (skip-atmosphere cur))
                              (c (cur-char cur))
                              (plain (not (hash-pending? cur))))
                         (cond ((and plain (char=? c close)) (closed-list syns items-d start cur))
                               ((and plain (char=? c #\]) (fx26?)) (fail cur (reserved-message c)))
                               ((and plain (char-in? c ")]"))
                                (fail-expected cur close (found-instead c)))
                               ((and plain (char=? c #\.)) (dot cur items items-d syns))
                               (else (more (read-datum cur) items items-d syns))))))))
               ;; One more item read, `r`.
               (more (subr reading (result data datum syns) result)
                 (lambda (r items items-d syns)
                   (let ((d (syn->datum (car r))))
                     (loop (cdr r) (cons d items) (cons d items-d) (cons (car r) syns)))))
               ;; After a `.`: the tail of a dotted list, or an atom that
               ;; starts with one.
               (dot (subr reading (cursor data datum syns) result)
                 (lambda (cur items items-d syns)
                   (let ((next (advance cur)))
                     (if (delimiter? (cur-char next))
                         (read-dotted next start close items items-d syns (cur-pos cur))
                         (more (read-atom-from next (cur-pos cur) ".") items items-d syns))))))
        (loop cur nil no-data nil))))
    (read-dotted (->* (cursor int char data datum syns int) result)
      (lambda (cur start close items items-d syns dot)
        (marking (list-entry m-dotted start close items-d)
          (lambda ()
            (if (null? items)
                (fail-at cur dot "`.` must follow at least one element")
                (let ((cur (skip-atmosphere cur)))
                  (if (closes? cur close)
                      (fail-at cur dot "expected a datum after `.`")
                      (let* ((r (read-datum cur)) (cur (skip-atmosphere (cdr r))))
                        (if (closes? cur close)
                            (closed-dotted syns r items start cur)
                            (fail-expected cur close "` after the tail of a dotted list"))))))))))
  ;;; --------------------------------------------------------------- `#` syntax
  ;;; `start` is where the `#` was; `cur` is at the character after it.
  (read-hash (->* (int cursor) result)
    (lambda (start cur)
      (marking (entry m-hash start)
        (lambda ()
          (let ((c (cur-char cur)))
            (case c
              ((#\()
               (let ((r (read-list (advance cur) start #\))))
                 (tagcase (car r)
                   (lst (items d a b xpn)
                     (cons (vec items (datum-list->vector d) start b 0) (cdr r)))
                   (else x (fail-at (cdr r) start "a vector cannot be a dotted list")))))
              ((#\\) (read-char (advance cur) start))
              ((#\t #\f #\T #\F) (read-bool cur start))
              ((#\u #\U) (read-bytes start cur))
              ((#\L #\l)
               (if (fx26?) (read-tagged start cur) (unknown-hash cur start (char-string c))))
              ((#\r) (if (fx26?) (raw-open start (advance cur) 0) (unknown-hash cur start "r")))
              ((#\b #\B #\o #\O #\d #\D #\x #\X #\e #\E #\i #\I) (read-atom-from cur start "#"))
              (else
               (cond ((and (char=? c #\%) (fx26?)) (read-fx-module cur start))
                     ((and (char=? c #\:) (fx26?)) (read-keyword (advance cur) start))
                     ((char-numeric? c)
                      (fail-at cur start "datum labels are not supported by the eager reader"))
                     (else (unknown-hash cur start (char-string c)))))))))))
  ;; FX-26's `#Ltag"text"`, a tagged literal, `cur` at the `L`: read as
  ;; `(literal:tag #utf8"text")`, a use of the name `literal:tag`, as the
  ;; Rust reader's `read_tagged`.
  (read-tagged (->* (int cursor) result)
    (lambda (start cur)
      (let* ((w (read-word cur)) (word (car w)) (cur (cdr w)) (n (string-length word)))
        (cond ((not (and (> n 1) (tag-chars? word 1)))
               (fail-at cur start (string-append tag-message word "`")))
              ((not (char=? (cur-char cur) #\"))
               (fail cur (string-append "expected `\"` after `#" word "`")))
              (else
               (let* ((at (cur-pos cur))
                      (r (read-string (advance cur) at #f))
                      (head (string->symbol (string-append "literal:" (substring word 1 n))))
                      (text (tagcase (car r)
                              (atom (d a b xpn)
                                (if (string? d) (atom (string->utf8 d) a b 0) (car r)))
                              (else x x))))
                 (cons (lst (the syns (list (atom head start at 0) text))
                            (datum-list2 head (syn->datum text))
                            start
                            (cur-pos (cdr r)) 0)
                       (cdr r))))))))
  ;; FX-26's raw string, `#r"…"`, `#r#"…"#`, …: its text as written, no
  ;; escape in it, to the first `"` and as many `#` as it opened with (the
  ;; Rust reader's `read_raw`). `cur` past the `r` and `n` `#`s.
  (raw-open (->* (int cursor int) result)
    (lambda (start cur n)
      (case (cur-char cur)
        ((#\#) (raw-open start (advance cur) (+ n 1)))
        ((#\")
         (let ((data (cur-data cur)) (pos (+ (cur-pos cur) 1)))
           (raw-run start n data (next-char pos data) pos nil)))
        (else (fail cur "expected `\"` after `#r` and its `#`s")))))
  ;; Character `c` at `pos` in hand, the text so far `acc`, newest first.
  ;; Nothing is read past the closing `#`, which may end the input.
  (raw-run (->* (int int syns char int chars) result)
    (lambda (start n data c pos acc)
      (cond ((not (char=? c #\"))
             (raw-run start n data (next-char (+ pos 1) data) (+ pos 1) (cons c acc)))
            ((= n 0) (raw-done start data (+ pos 1) acc))
            (else (raw-close start n data (next-char (+ pos 1) data) (+ pos 1) 0 acc)))))
  ;; After a `"` and `k` of the `n` `#`s, `c` at `pos` in hand: the end, or
  ;; the `"` and those `#`s text.
  (raw-close (->* (int int syns char int int chars) result)
    (lambda (start n data c pos k acc)
      (cond ((not (char=? c #\#)) (raw-run start n data c pos (raw-hashes k (cons #\" acc))))
            ((= (+ k 1) n) (raw-done start data (+ pos 1) acc))
            (else (raw-close start n data (next-char (+ pos 1) data) (+ pos 1) (+ k 1) acc)))))
  (raw-done (->* (int syns int chars) result)
    (lambda (start data end acc)
      (cons (atom (acc->string acc) start end 0) (make-cursor nil end data nil))))
  ;; A string read from `start`, `r`, its text made a `utf8`.
  (utf8-of (->* (int result) result)
    (lambda (start r)
      (tagcase (car r)
        (atom (d a b xpn) (if (string? d) (atom-at (string->utf8 d) start (cdr r)) r))
        (else x r))))
  ;; Whether `word` is `utf8r` and `#`s.
  (raw-utf8-word? (->* (string) bool)
    (lambda (word)
      (and (>= (string-length word) 5) (string=? (substring word 0 5) "utf8r")
           (string=? (substring word 5 (string-length word))
                     (list->string (raw-hashes (- (string-length word) 5) nil))))))
  (raw-hashes (->* (int chars) chars)
    (lambda (k acc) (if (= k 0) acc (raw-hashes (- k 1) (cons #\# acc)))))
  ;; `#u8(…)`, or FX-26's `#u`, `#utf8"…"` or `#u8"…"`: `cur` at the `u`.
  (read-bytes (->* (int cursor) result)
    (lambda (start cur)
      (let* ((w (read-word cur)) (word (car w)) (cur (cdr w)))
        (cond ((and (string-ci=? word "u") (fx26?))
               ;; FX-26's unit, its own datum (no symbol's: `|#u|` is one,
               ;; `TODO.md` §371), beside `#u8(`.
               (atom-at unit-datum start cur))
              ((and (raw-utf8-word? word) (fx26?))
               ;; UTF-8 text written raw, `#utf8r##"…"##`: the word ends at
               ;; the `"`, its `#`s in it.
               (if (char=? (cur-char cur) #\")
                   (utf8-of start (raw-open start cur (- (string-length word) 5)))
                   (fail cur "expected `\"` after `#utf8r` and its `#`s")))
              ((and (string=? word "utf8") (fx26?))
               ;; UTF-8 text, a string's escapes.
               (if (char=? (cur-char cur) #\")
                   (utf8-of start (read-string (advance cur) start #f))
                   (fail cur "expected `\"` after `#utf8`")))
              ((not (string-ci=? word "u8")) (unknown-hash cur start word))
              ;; A bytevector written as text, SRFI 207's `#u8"…"`.
              ((and (char=? (cur-char cur) #\") (fx26?)) (read-string (advance cur) start #t))
              ((not (char=? (cur-char cur) #\())
               (fail cur (if (fx26?)
                             "expected `(` or `\"` after `#u8`"
                             "expected `(` after `#u8`")))
              (else
               (let* ((r (read-list (advance cur) start #\))) (d (syn->datum (car r))))
                 (if (bytes? d)
                     (atom-at (datum-list->bytevector d) start (cdr r))
                     ;; The Rust reader points at the element; elements carry
                     ;; no positions here, so this points at `#u8`.
                     (fail-at (cdr r) start bytes-message)))))))))

;;; ------------------------------------------------------------- the driver

;; The cursor `after`, with `s` added to the top-level data.
(define with-datum (->* (cursor syn) cursor)
  (lambda (after s) (make-cursor (cur-look after) (cur-pos after) (cons s (cur-data after)) nil)))
(define read-top (->* (cursor) void)
  (lambda (cur)
    (letrec ((loop (subr reading (cursor) void)
               (lambda (cur)
                 (marking (top-entry)
                   (lambda ()
                     (let* ((cur (skip-atmosphere cur)) (r (read-datum cur)))
                       (loop (with-datum (cdr r) (car r)))))))))
      (loop cur))))

;; A reader with nothing read yet, for Scheme or for FX-26.
;; Reading from position `at`: 0 for a program, or a loaded file's base,
;; so that its positions are already its own (`read-text-at`).
(define start-reading-at (->* (bool bool int) state)
  (lambda (fx26 own at)
    (eager-run
     (lambda ()
       (with-mark dialect-key fx26 (lambda () (with-mark own-key own (lambda ()
         (read-top (make-cursor (cons (next-char at nil) nil) at nil nil))))))))))
(define eager-start (->* () state) (lambda () (start-reading-at #f #f 0)))
(define eager-start-fx26 (->* () state) (lambda () (start-reading-at #t #f 0)))
(define eager-start-fx26-own (->* () state) (lambda () (start-reading-at #t #t 0)))

;; `forms`, a text's, a string among the binders of its first form,
;; `(module-parameters (binder …))`, dropped: a comment, as among a module's
;; items (TODO §304, Heist's should-work note, entry 19). Read past here, as
;; the text is read, so that nothing that reads the binders meets one; the
;; text keeps it. `heap_syn.rs`'s `unnoted` is the same.
(define parameters-unnoted (->* (syns) syns)
  (lambda (forms)
    (if (null? forms) forms (cons (first-unnoted (car forms)) (cdr forms)))))
(define first-unnoted (->* (syn) syn)
  (lambda (f)
    (tagcase f
      (lst (items d a b xpn)
        (if (and (pair? items) (pair? (cdr items)) (null? (cdr (cdr items)))
                 (named? (car items) "module-parameters"))
            (tagcase (car (cdr items))
              (lst (bs bd ba bb bx)
                (let ((kept (syns-unnoted bs)))
                  (if (= (length kept) (length bs))
                      f
                      (let ((l (if (null? kept)
                                   (atom no-data ba bb bx)
                                   (lst kept (data-unnoted bd) ba bb bx))))
                        (lst (list (car items) l)
                             (cons (car d) (cons (syn->datum l) no-data))
                             a b xpn)))))
              (else x f))
            f))
      (else x f))))
;; Whether `s` is the symbol `name`.
(define named? (->* (syn string) bool)
  (lambda (s name)
    (tagcase s
      (atom (d a b xpn) (and (symbol? d) (string=? (symbol->string d) name)))
      (else x #f))))
;; Whether `s` is a string.
(define note? (->* (syn) bool)
  (lambda (s) (tagcase s (atom (d a b xpn) (string? d)) (else x #f))))
(define syns-unnoted (->* (syns) syns)
  (lambda (xs)
    (cond ((null? xs) xs)
          ((note? (car xs)) (syns-unnoted (cdr xs)))
          (else (cons (car xs) (syns-unnoted (cdr xs)))))))
(define data-unnoted (->* (datum) datum)
  (lambda (ds)
    (cond ((null? ds) ds)
          ((string? (car ds)) (data-unnoted (cdr ds)))
          (else (cons (car ds) (data-unnoted (cdr ds)))))))

;; For a driver: every form of `text`, as the reader reads it with a newline
;; after, or nothing if it does not read to the end (the driver says where,
;; from a reader that places errors). All of it in here, so that the front
;; end run as register code reads as register code (`read_to_syns`). Its
;; positions from `at`: a loaded file's base, its positions its own.
(define read-text-at
  (->* (string int bool) (listof syns acyclic))
  (lambda (text at own)
    (let ((st (eager-feed (eager-feed-string (start-reading-at #t own at) text)
                          (integer->char 10))))
      (if (string=? (symbol->string (eager-status st)) "complete")
          (list (parameters-unnoted (eager-state-syntax st)))
          nil))))
;; The same, from position 0.
(define read-text (->* (string) (listof syns acyclic))
  (lambda (text) (read-text-at text 0 #f)))
