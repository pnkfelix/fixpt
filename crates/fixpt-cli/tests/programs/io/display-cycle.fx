;; A cycle in data at a region (`TODO.md` §357): printed as far as the walk's
;; fuel goes, 10000 values, then `…`, on every machine alike.
(define c (pairof (datumof @db) (datumof @db) @db)
  (rcons (place-of @db) 1 (rcons (place-of @db) 2 nil)))
(set-cdr! c c)
(begin (write c) #u)
