;;; One checker for macros, step 2b: a macro's own library (`macros.rs`'s `own_families`,
;;; `use_entries` and `macs_closed`; `worlds.rs`'s `extension`): the constructors of the macros a
;;; template uses, the binders of macros of signatures and their uses (step 2g), and the macro's own
;;; families, after the kernel's library (`macros-templates.fx`, which this file loads and gives
;;; on, `templates-module`).

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define templates-module ((proj (load-module "fx26:macros-templates.fx") rs re rm rc rp)))
(define macros-module (with templates-module macros-module))
(define files-module (with macros-module files-module))
(import files-module aliased?)
(define words-module (with files-module words-module))
(import words-module alias-word)
(define align-module (with files-module align-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types lst (type syn))
(import parser-module syn-symbol? syn-symbol len nth)
(import types-module split s-pair s-import s-export s-union s-bvar s-mu s-many s-typed bind-rib
        bind-cage ring-rib show-syn syntax-sig-of (type sty stys bind entries rings))
(define nodes-module (with align-module nodes-module))
(import nodes-module sorted-strings syntax-sig-read (type strings macro))
(define worlds-module (with align-module worlds-module))
(import worlds-module words-out (type families said-params))
(import align-module defined macro-of)
(define defines-module (with macros-module defines-module))
(import defines-module syn-at)
(import templates-module kernel-families kernel-entries own-texts lib-not lib-subs kernel-world
        members-of families-added! own-closed count-families entry-count taken dropped
        family-texts lib-defs subs-of lib-families-said joined-lines lib-tools coercions
        kernel-pattern kernel-count text-index place=? (type entry text-pairs members))

(define-type own-state (tupleof families (listof entry acyclic) strings strings text-pairs))
(define own-saved (->* () own-state)
  (lambda () (tuple (get kernel-families) (get kernel-entries) (get own-texts) (get lib-not)
                    (get lib-subs))))
(define own-restored! (->* (own-state) unit)
  (lambda (o)
    (begin (set kernel-families (extract o 1)) (set kernel-entries (extract o 2))
           (set own-texts (extract o 3)) (set lib-not (extract o 4)) (set lib-subs (extract o 5))
           (set uses-not nil) (set use-aliases nil))))

;; The constructors of the macros template `t` uses (`macros.rs`'s `use_entries`): each macro
;; named at the head of a list in it, its signature translated as a kernel form's is, entries of
;; kind 3 (`u-m`, `ui-m` a choice's member `i`), the families their parts are of added; and why each
;; other cannot be, by name (`uses-not`).
(define uses-not (ref text-pairs rs) (new nil))
;; The aliases of kernel's forms it uses, `(define-syntax also-if if)`: each its form's word.
(define use-aliases (ref text-pairs rs) (new nil))
(define uses-added! (->* (syn) unit)
  (lambda (t)
    (begin (set uses-not nil) (set use-aliases nil) (set use-binders nil)
           (uses-each! (sorted-strings (macro-heads t nil) nil)))))
(define macro-heads (->* (syn strings) strings)
  (lambda (s out)
    (let ((p (split s)))
      (if (null? p)
          out
          (heads-in s (let ((h (car p)))
                        (if (and (syn-symbol? h) (defined-macro? (syn-symbol h))
                                 (not (text-in? (§symbol->string (syn-symbol h)) out)))
                            (cons (§symbol->string (syn-symbol h)) out)
                            out)))))))
(define heads-in (->* (syn strings) strings)
  (lambda (s out)
    (let ((p (split s))) (if (null? p) out (heads-in (car (cdr p)) (macro-heads (car p) out))))))
(define defined-macro? (->* (symbol) bool)
  (lambda (n) (not (null? (macro-of n (get defined))))))
(define text-in? (->* (string strings) bool)
  (lambda (x xs) (and (not (null? xs)) (or (string=? x (car xs)) (text-in? x (cdr xs))))))
(define uses-each! (->* (strings) unit)
  (lambda (ns) (if (null? ns) #u (begin (use-added! (car ns)) (uses-each! (cdr ns))))))
(define use-added! (->* (string) unit)
  (lambda (n)
    (let ((m (car (macro-of (§string->symbol n) (get defined)))))
      ;; An alias of a kernel's form: the form's constructors (`Lib::with_aliases`).
      (if (aliased? m)
          (set use-aliases
               (cons (tuple n (alias-word (extract m 3) (if (null? (extract m 2)) 0 1)))
                     (get use-aliases)))
          (use-made! n m)))))
(define use-made! (->* (string macro) unit)
  (lambda (n m)
    (let* ((sig (extract m 1))
           (why (cond ;; Procedural, of no contract: refused, in Herman's words; of one, a macro by
                      ;; its signature.
                      ((= (extract m 4) 3)
                       (string-append "refused: `" n "` is a procedural macro, whose binding "
                                      "structure no signature says: not in a template"))
                      ((not (null? (extract m 3))) "a macro of a `poly` signature: not yet")
                      ;; Its uses define a macro (step 2g): of a signature, where its own parts
                      ;; are, a binder of it; elsewhere, not yet.
                      ((and (binds-macro? sig) (not (rib-binds-macro? sig)))
                       (string-append "a macro whose uses define a macro, other than where its "
                                      "parts are: not yet"))
                      (else ""))))
      (if (not (string=? why ""))
          (set uses-not (cons (tuple n why) (get uses-not)))
          (let* ((fs (get kernel-families)) (es (get kernel-entries))
                 (ms (tagcase sig
                       (s-union (xs) (members-of n xs 0 nil))
                       (else y (list (tuple n (the (listof int acyclic) nil) sig)))))
                 (bs (get use-binders))
                 (r (use-members ms (extract m 4))))
            (if (string=? r "")
                #u
                (begin (set kernel-families fs) (set kernel-entries es) (set use-binders bs)
                       (set uses-not
                            (cons (tuple n (string-append "its signature not translated: " r))
                                  (get uses-not))))))))))
;; Each member said, an entry; why the first not ("" if each is).
(define use-members (->* (members int) string)
  (lambda (ms made)
    (if (null? ms)
        ""
        (let ((said (kernel-world (extract (car ms) 3) made nil 3 (extract (car ms) 1) 0
                                  (extract (car ms) 2))))
          (if (and (>= (string-length said) 16) (string=? (substring said 0 16) "not translated: "))
              (substring said 16 (string-length said))
              (let ((b (macro-binders (extract (car ms) 3) (sig-pattern (extract (car ms) 3)))))
                (begin
                  (if (null? b)
                      #u
                      (set use-binders (cons (tuple (extract (car ms) 1) (extract (car ms) 2) b)
                                             (get use-binders))))
                  (use-members (cdr ms) made))))))))
;; Whether signature `t` binds a macro anywhere (`macros.rs`'s `binds_macro`).
(define binds-macro? (->* (sty) bool)
  (lambda (t)
    (tagcase t
      (s-import (s b) (or (bind-macro? b) (binds-macro? s)))
      (s-export (s b) (or (bind-macro? b) (binds-macro? s)))
      (s-pair (a d) (or (binds-macro? a) (binds-macro? d)))
      (s-mu (s r p) (binds-macro? s))
      (s-many (s) (binds-macro? s))
      (s-typed (s h) (binds-macro? s))
      (s-union (ms) (any-binds-macro? ms))
      (else y #f))))
(define any-binds-macro? (->* (stys) bool)
  (lambda (ms) (and (not (null? ms)) (or (binds-macro? (car ms)) (any-binds-macro? (cdr ms))))))
(define bind-macro? (->* (bind) bool)
  (lambda (b)
    (tagcase b (bind-rib (es) (rib-macro? es)) (bind-cage (rs) (rings-macro? rs)) (else y #f))))
(define rib-macro? (->* (entries) bool)
  (lambda (es)
    (and (not (null? es)) (or (>= (extract (car es) 2) 100) (rib-macro? (cdr es))))))
(define rings-macro? (->* (rings) bool)
  (lambda (rs)
    (and (not (null? rs))
         (or (tagcase (car rs) (ring-rib (es) (rib-macro? es)) (else y #f))
             (rings-macro? (cdr rs))))))
(define own-library (->* (families syn (listof int acyclic)) (tupleof string string))
  (lambda (fs template ds)
    (let ((own (count-families (get kernel-families))) (es (entry-count (get kernel-entries))))
      (begin
        (uses-added! template)
        ;; The binders of macros of signatures (step 2g): its uses', then `ds`, its defined
        ;; macros' and its own.
        (macs-closed! (append (use-deltas (get use-binders)) ds))
        (set kernel-entries (macs-typed (get kernel-entries)))
        (families-added! fs)
        (let ((why (own-closed own own)))
          (if (not (string=? why ""))
              (tuple "" why)
              (let* ((all (get kernel-families))
                     (u (set own-texts (sorted-strings (family-texts (dropped all own)) nil)))
                     (u (set lib-not nil))
                     (mine (taken (get kernel-entries) (- (entry-count (get kernel-entries)) es)))
                     (defs (sorted-strings (lib-defs mine nil) nil))
                     (u (set lib-subs (subs-of all all 0 own)))
                     (nots (sorted-strings (get lib-not) nil)))
                (if (not (null? nots))
                    (tuple "" (string-append "a constructor of the macro's own families, "
                                             (car nots)))
                    (tuple (string-append (macs-part (get mac-texts) 0)
                                          (lib-families-said (get own-texts)) (joined-lines defs)
                                          (lib-tools (get own-texts))
                                          (joined-lines (sorted-strings (coercions (get lib-subs))
                                                                        nil)))
                           "")))))))))
;;; ------------------------------------------------------------ binders of macros (step 2g)

;; The parts of pattern `pattern` that signature `sig` says bind a macro of a signature, `(ℓ (macro
;; σ made))` in its rib where its own parts are (`macros.rs`'s `macro_binders`): each its name and
;; that signature's δ.
(define-type mac-binders (listof (tupleof string int) acyclic))
(define macro-binders (->* (sty syn) mac-binders)
  (lambda (sig pattern)
    (tagcase sig
      (s-export (s b)
        (tagcase b (bind-rib (es) (rib-binders es pattern)) (else y (the mac-binders nil))))
      (else y (the mac-binders nil)))))
(define rib-binders (->* (entries syn) mac-binders)
  (lambda (es pattern)
    (if (null? es)
        nil
        (let ((d (extract (car es) 2)) (at (syn-at pattern (extract (car es) 1)))
              (rest (rib-binders (cdr es) pattern)))
          (if (and (>= d 100) (not (null? at)) (syn-symbol? (car at)))
              (cons (tuple (§symbol->string (syn-symbol (car at))) d) rest)
              rest)))))
;; The pattern made from signature `t` (`kernel-world`'s).
(define sig-pattern (->* (sty) syn)
  (lambda (t) (begin (set kernel-count 0) (kernel-pattern (words-out t)))))
;; Whether `t` binds a macro only where its own parts are, in its rib.
(define rib-binds-macro? (->* (sty) bool)
  (lambda (t)
    (tagcase t
      (s-export (s b) (and (tagcase b (bind-rib (es) #t) (else y #f)) (not (binds-macro? s))))
      (else y #f))))
;; The binders of macros the uses' signatures say, each its entry's name and its binders.
(define use-binders
  (ref (listof (tupleof string (listof int acyclic) mac-binders) acyclic) rs) (new nil))
(define use-deltas
  (->* ((listof (tupleof string (listof int acyclic) mac-binders) acyclic)) (listof int acyclic))
  (lambda (us)
    (if (null? us) nil (append (deltas-of (extract (car us) 3)) (use-deltas (cdr us))))))
(define deltas-of (->* (mac-binders) (listof int acyclic))
  (lambda (bs) (if (null? bs) nil (cons (extract (car bs) 2) (deltas-of (cdr bs))))))
;; The signatures of the binders of δs `ds`, and those of the binders their uses bind, to a fixed
;; point, sorted by their texts (`mac-texts`; `macros.rs`'s `macs_closed`): each one's uses'
;; constructor an entry of kind 4 (`m-macI-use`), its families added.
(define mac-texts (ref strings rs) (new nil))
(define macs-closed! (->* ((listof int acyclic)) unit)
  (lambda (ds) (set mac-texts (sorted-strings (macs-found ds nil) nil))))
(define macs-found (->* ((listof int acyclic) strings) strings)
  (lambda (work done)
    (if (null? work)
        done
        (let ((text (show-syn (syntax-sig-of (car work)))) (read (syntax-sig-read (car work))))
          (if (or (text-in? text done) (null? read))
              (macs-found (cdr work) done)
              (let* ((t (extract (car read) 1))
                     (said (kernel-world t (extract (car read) 2) nil 4 text 0 nil)))
                (if (and (>= (string-length said) 14)
                         (string=? (substring said 0 14) "not translated"))
                    (macs-found (cdr work) done)
                    (macs-found (append (cdr work) (deltas-of (macro-binders t (sig-pattern t))))
                                (cons text done)))))))))
;; Each entry, a use's of a macro whose signature binds macros, or a use's of a macro a binder
;; binds (kind 4), its binders' parameters typed (`mac-typed`); the latter's use, `(bvar . σ)`,
;; its head a reference to the binder of the world the use is at (`m-mrefI`), its parts named by
;; their places after it.
(define macs-typed (->* ((listof entry acyclic)) (listof entry acyclic))
  (lambda (es) (if (null? es) nil (cons (mac-entry (car es)) (macs-typed (cdr es))))))
(define mac-entry (->* (entry) entry)
  (lambda (e)
    (cond
      ((= (extract e 1) 4)
       (let* ((j (text-index (extract e 2) (get mac-texts) 0)) (t (extract e 4)) (ws (extract e 7))
              (w0 (if (null? ws) "w0" (car ws)))
              (b (binders-shifted (macro-binders t (sig-pattern t))))
              (p0 (tuple "p0" (string-append "(mref" (int->string j) " " w0 ")"))))
         (tuple 4 (extract e 2) j (s-pair (s-bvar) t)
                (mac-typed (cons p0 (params-shifted (extract e 5))) b) (extract e 6) ws
                (extract e 8) (extract e 9))))
      ((= (extract e 1) 3)
       (let ((b (binders-named (extract e 2) (extract e 9) (get use-binders))))
         (if (null? b)
             e
             (tuple 3 (extract e 2) (extract e 3) (extract e 4) (mac-typed (extract e 5) b)
                    (extract e 6) (extract e 7) (extract e 8) (extract e 9)))))
      (else e))))
(define binders-named
  (->* (string (listof int acyclic)
           (listof (tupleof string (listof int acyclic) mac-binders) acyclic))
       mac-binders)
  (lambda (n p us)
    (cond ((null? us) nil)
          ((and (string=? n (extract (car us) 1)) (place=? p (extract (car us) 2)))
           (extract (car us) 3))
          (else (binders-named n p (cdr us))))))
;; Parameter name `pK` made `pK+1`.
(define name-shifted (->* (string) string)
  (lambda (n)
    (if (and (> (string-length n) 1) (char=? (string-ref n 0) #\p))
        (string-append "p" (int->string (+ 1 (digits-value n 1 0))))
        n)))
(define digits-value (->* (string int int) int)
  (lambda (s i k)
    (if (= i (string-length s))
        k
        (digits-value s (+ i 1) (+ (* k 10) (- (char->integer (string-ref s i)) 48))))))
(define params-shifted (->* (said-params) said-params)
  (lambda (ps)
    (if (null? ps)
        nil
        (cons (tuple (name-shifted (extract (car ps) 1)) (extract (car ps) 2))
              (params-shifted (cdr ps))))))
(define binders-shifted (->* (mac-binders) mac-binders)
  (lambda (bs)
    (if (null? bs)
        nil
        (cons (tuple (name-shifted (extract (car bs) 1)) (extract (car bs) 2))
              (binders-shifted (cdr bs))))))
;; Said parameters `ps`, each binders `bs` names a binder of a macro of a signature, typed by it:
;; `(binder a b)` made `(macI a b)`, `I` its signature's place among `mac-texts` (`worlds.rs`'s
;; `mac_typed`).
(define mac-typed (->* (said-params mac-binders) said-params)
  (lambda (ps bs)
    (if (null? ps)
        nil
        (let* ((n (extract (car ps) 1)) (t (extract (car ps) 2)) (d (binder-delta n bs)))
          (cons (if (and (not (null? d)) (>= (string-length t) 8)
                         (string=? (substring t 0 8) "(binder "))
                    (tuple n (string-append "(mac" (int->string (mac-index (car d))) " "
                                            (substring t 8 (string-length t))))
                    (car ps))
                (mac-typed (cdr ps) bs))))))
(define binder-delta (->* (string mac-binders) (listof int acyclic))
  (lambda (n bs)
    (cond ((null? bs) nil) ((string=? n (extract (car bs) 1)) (list (extract (car bs) 2)))
          (else (binder-delta n (cdr bs))))))
;; The place of the signature δ `d` says among `mac-texts`, 0 if none.
(define mac-index (->* (int) int)
  (lambda (d)
    (let ((k (text-index (show-syn (syntax-sig-of d)) (get mac-texts) 0))) (if (< k 0) 0 k))))
;; The library's sorts of the binders of macros of signatures `ts`, the `i`th on (`worlds.rs`'s
;; `macs_part`).
(define macs-part (->* (strings int) string)
  (lambda (ts i)
    (if (null? ts) "" (string-append (mac-part (car ts) i) (macs-part (cdr ts) (+ i 1))))))
(define mac-part (->* (string int) string)
  (lambda (text i)
    (let* ((k (int->string i)) (m (string-append "m-mac" k)) (r (string-append "m-mref" k))
           (ab "(plambda ((a type) (b type))"))
      (string-append
       ";; " text "\n(define-generative (" m " (a type) (b type)) symbol #:seal up-" m
       " #:unseal down-" m ")\n" "(define* " m "-define (poly ((a type) (b type)) (subr pure ((" m
       " a b) (m-rules a)) (m-form a b)))\n  " ab
       " (lambda (n r) ((proj up-m-form a b) (cons 'define-synta" "x (cons ((proj down-" m
       " a b) n) (cons ((proj down-m-rules a) r) '())))))))\n" "(define* " m
       "-define/sig (poly ((a type) (b type)) (subr pure ((" m
       " a b) datum (m-rules a)) (m-form a b)))\n  " ab
       " (lambda (n s r) ((proj up-m-form a b) (cons 'define-syn" "tax (cons ((proj down-" m
       " a b) n) (cons s (cons ((proj down-m-rules a) r) '()))))" "))))\n" "(define* m-own-mac" k
       " (poly ((a type) (b type)) (subr pure ((m-own a b)) (" m " a b)))\n  " ab
       " (lambda (x) ((proj up-" m " a b) ((proj down-m-own a b) x)))))\n" "(define-generative (" r
       " (w type)) symbol #:seal up-" r " #:unseal down-" r ")\n" "(define* " m
       "-ref (poly ((a type) (b type)) (subr pure ((" m " a b)) (" r " b)))\n  " ab
       " (lambda (x) ((proj up-" r " b) ((proj down-" m " a b) x)))))\n" "(define* m-own-mac" k
       "-ref (poly ((x type) (f type) (w type)) (subr pure ((m-o" "wn x f) (m-in f w)) (" r
       " w)))\n  (plambda ((x type) (f type) (w type)) (lambda (o" " e) ((proj up-" r
       " w) ((proj down-m-own x f) o)))))\n" "(define* m-weaken-mref" k
       " (poly ((a type) (b type)) (subr pure ((m-own a b) (" r " a)) (" r " b)))\n  " ab
       " (lambda (o x) ((proj up-" r " b) ((proj down-" r " a) x)))))\n" "(define* m-weaken-mac" k
       " (poly ((a type) (f type) (b type)) (subr pure ((m-own a" " f) (" m " a b)) (" m
       " f b)))\n  (plambda ((a type) (f type) (b type)) (lambda " "(o x) ((proj up-" m
       " f b) ((proj down-" m " a b) x)))))\n" "(define* m-in-mac" k
       " (poly ((f type) (a type) (b type)) (subr pure ((" m
       " a b) (m-in f a)) (m-in f b)))\n  (plambda ((f type) (a t"
       "ype) (b type)) (lambda (x e) ((proj up-m-in f b) ((proj " "down-m-in f a) e)))))\n"))))

