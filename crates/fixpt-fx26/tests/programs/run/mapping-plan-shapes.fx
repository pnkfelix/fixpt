;;; Keys whose descriptions name types within named types, as a table's
;;; plan compiles them (`TODO.md` §324, step 4; `fixpt_runtime::eqtable`'s
;;; `Compiler`): a name within a name, and a name used inside another's
;;; body. Each value below is a table's count, then what keys made again find.
;; Lists of lists: the inner list's name within the outer's.
(define-type ints (listof int acyclic))
(define-type rows (listof ints acyclic))
(define grids (the (mapping rows int @t) (make-mapping (identity-of rows))))
(begin (mapping-set! grids (list (list 1 2) (list 3)) 1)
       (mapping-set! grids (list (list 1 2) (cons 3 nil)) 2)
       (mapping-set! grids (list (list 1) (list 2 3)) 3)
       (mapping-set! grids (list nil (list 1 2 3)) 4) (mapping-set! grids nil 5))
(list (mapping-count grids) (mapping-ref grids (list (list 1 2) (list 3)) 0)
      (mapping-ref grids (list (list 1) (list 2 3)) 0) (mapping-ref grids (list (list 1 2 3)) 0)
      (mapping-ref grids nil 0))
;; A rose tree: a datatype whose node holds a list of itself, the list's
;; name inside the datatype's, its items the datatype's.
(define-datatype rose (bud int) (stem int (listof rose acyclic)))
(define roses (the (mapping rose int @t) (make-mapping (identity-of rose))))
(begin (mapping-set! roses (stem 1 (list (bud 2) (stem 3 (list (bud 4))))) 1)
       (mapping-set! roses (stem 1 (list (bud 2) (stem 3 (cons (bud 4) nil)))) 2)
       (mapping-set! roses (stem 1 (list (bud 2) (stem 3 nil))) 3)
       (mapping-set! roses (stem 1 nil) 4) (mapping-set! roses (bud 1) 5))
(list (mapping-count roses) (mapping-ref roses (stem 1 (list (bud 2) (stem 3 (list (bud 4))))) 0)
      (mapping-ref roses (stem 1 (list (bud 2) (stem 3 nil))) 0) (mapping-ref roses (bud 1) 0)
      (mapping-ref roses (stem 1 (list (bud 2))) 0))
;; `eqv?` by the same plan.
(list (eqv? (stem 1 (list (bud 2))) (stem 1 (list (bud 2)))) (eqv? (stem 1 nil) (bud 1))
      (eqv? (list (list 1 2) nil) (list (cons 1 (list 2)) nil))
      (eqv? (list (list 1)) (list (list 2))))
;; A product of a sum and a list, many keys: the table grows, its entries
;; relinked by the hashes kept, and every key found again.
(define-type cell (productof (#:at (sumof (#:row int) (#:col int))) (#:path ints)))
(define cells (the (mapping cell int @t) (make-mapping (identity-of cell))))
;; A key for each `i`: a row or a column, and a path.
(define key (subr pure (int) cell)
  (lambda (i)
    (product (#:at (if (= (modulo i 2) 0) (sum #:row i) (sum #:col i))) (#:path (list i (- 0 i))))))
(define-effect ef (maxeff spin (read @globals) (read @t) (write @t) (alloc @t)))
(define fill! (subr ef (int) unit)
  (lambda (i) (if (>= i 3000) #u (begin (mapping-set! cells (key i) i) (fill! (+ i 1))))))
(define found (subr ef (int int) int)
  (lambda (i n)
    (if (>= i 3000) n (found (+ i 1) (if (= (mapping-ref cells (key i) -1) i) (+ n 1) n)))))
(begin (fill! 0)
       (list (mapping-count cells) (found 0 0)
             (mapping-ref cells (product (#:at (sum #:col 2)) (#:path (list 2 -2))) -1)))
