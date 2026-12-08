;;; Mutable data at a region constant's place (`docs/fx26.md`, "A region
;;; constant's place"): `rnew`, `rmake-array` and `rmake-string` at
;;; `(place-of @c)`, a `(ref t @c)`, an `(arrayof t @c)` and a `(stringof
;;; @c)` as `new` and the rest typed at `@c` make; kept in globals, written
;;; and read after.
(define count (ref int @db) (rnew (place-of @db) 0))
(define cells (arrayof int @db) (rmake-array (place-of @db) 4 1))
(define name (stringof @db) (rmake-string (place-of @db) 3 #\z))
(define bump! (subr (maxeff (read @globals) (read @db) (write @db) spin) (int) unit)
  (lambda (i) (begin (set count (+ (get count) 1)) (array-set! cells i (+ (array-ref cells i) i)))))
(bump! 2)
(bump! 3)
(list (get count) (array-ref cells 2) (array-ref cells 3) (string-length name))
