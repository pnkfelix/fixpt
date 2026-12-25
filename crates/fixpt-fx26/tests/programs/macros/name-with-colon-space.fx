;; => 5
;; A macro whose name has `: ` in it (`TODO.md` §366): shadow mode reads
;; its name from the elaboration's report as the writer writes it, `|my:
;; id|`, so it says nothing of it. Before, the report was split at the
;; name's `: `, and its rest was checked as the elaboration, refused.
(define-syntax |my: id|
  (macro (_ expr) expr)
  (syntax-rules ((_ e) e)))
(|my: id| 5)
