;; => "cards; before general 4 checked; before all 3; refused as said: #t"
;; Barriers read as data (`fx26:convention.fx`, `TODO.md` §347): the two
;; conventions this machine supports (`native-conventions`), the one whose
;; barrier marks a card after a store and the one whose barrier calls a
;; routine before it, with its four tests in line and a routine that checks
;; what they decide (`check`); another runtime's, as
;; kayak's would be, read as well: a word of its state the test reads (a
;; marking cycle's), its routine keeping every register, a test of the old
;; value; and a comparison it has no room for, refused as it says.
(define cv (load-input "fx26:convention.fx"))
(define cvt (load-module "fx26:convention-types.fx"))
(define-type cv-read (select cvt cv-read))
(define kind (subr (maxeff (read @globals) spin) (cv-read) string)
  (lambda (r)
    (tagcase r
      (ok c (tagcase (extract c barrier)
              (cards x "cards")
              (before b (string-append "before " (extract b keeps) " "
                                       (int->string (list-length (extract b skips)))
                                       (if (extract b checks) " checked" "")))))
      (refused w w))))
(define all (listof (listof string acyclic) acyclic)
  (the (listof (listof string acyclic) acyclic) (native-conventions)))
(define before (listof string acyclic) (car (cdr all)))
;; Its clauses, the state's and the barrier's (the last two) put in place.
(define put-in (subr (maxeff (read @globals) (alloc @heap) spin)
                   ((listof string acyclic) string string) (listof string acyclic))
  (lambda (ts state barrier)
    (cond ((null? ts) nil)
          ((string=? (substring (car ts) 0 6) "(state")
           (cons state (put-in (cdr ts) state barrier)))
          ((string=? (substring (car ts) 0 8) "(barrier")
           (cons barrier (put-in (cdr ts) state barrier)))
          (else (cons (car ts) (put-in (cdr ts) state barrier))))))
(define state string
  (let ((t (car (cdr (cdr (cdr (cdr (cdr (cdr before)))))))))
    (string-append (substring t 0 (- (string-length t) 1)) " (marking 4000))")))
(define in string
  (if (string=? (car before) "(target x86_64)") "(in (slot r11) (value r9))"
      "(in (slot x16) (value x17))"))
(define theirs string
  (string-append "(barrier (before-store (entry state remember) " in " (keeps all))"
                 " (skip (eq (low new 3) (tag fixnum)) (eq (low old 3) (tag fixnum)))"
                 " (skip (eq (low new 3) (tag fixnum)) (eq (state marking) 0))"
                 " (skip (eq (low new 3) (tag immediate)) (eq (state marking) 0)))"))
(define odd string
  (string-append "(barrier (before-store (entry state remember) " in " (keeps all))"
                 " (skip (lt new 0)))"))
(define read (subr (maxeff (read @globals) spin) ((listof string acyclic)) cv-read)
  (lambda (ts) ((with cv cv-read-clauses) ts)))
(string-append
  (kind (read (car all))) "; " (kind (read before)) "; " (kind (read (put-in before state theirs)))
  "; refused as said: "
  (if (string=? (kind (read (put-in before state odd)))
                (string-append "the `barrier` clause is not one a convention holds: " odd))
      "#t"
      (kind (read (put-in before state odd)))))
