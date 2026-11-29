;;; `%identity-of` given the region its key's ref is at, as `identity-of` gives
;;; it; whatever its operand is written, the checker makes it the description.
((proj (proj %identity-of (ref int @k)) @k) '(9))
