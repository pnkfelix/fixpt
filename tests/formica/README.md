# Fixtures for Formica, translated from AnTT's

Formica programs that a kernel must accept (`accept/`) or refuse
(`reject/`), for the rules in [`docs/formica-rules.md`](../../docs/formica-rules.md).
**No kernel has run them yet.**

**Origin and licence.** Translated from `antt/fixtures/` of
`anthropics/rattle` at `3237c1496`, Copyright 2026 Anthropic PBC, under the
Apache License 2.0 ([`LICENSE`](LICENSE)). **Every file here but this one was
changed by the translation**, `scripts/formica-import.py`: the syntax is
Formica's, some names differ, and comments inside a declaration are dropped.
Each `.formica` file keeps its notice; the `.nf` files, which have none in AnTT
either, are under the same licence. AnTT's `NOTICE.md` credits the works that
its own theory follows.

**A fixture** begins:

```
;; expect: accept                    or: reject KIND ITEM
;; stage: K2a                        what it is expected to need (rule ST.1)
;; nf: ITEM                          NAME.nf holds ITEM's normal form
```

The comments after that are AnTT's own, in AnTT's notation; the files that they
name are AnTT's.

- `STAGES.tsv`: each fixture, its stage and what is expected.
- `LEFT-OUT.tsv`: the 219 of 2,293 that were not translated, each with why.
  Most are about proposition symbols, which Formica has not, or about AnTT's
  own syntax. Two came to AnTT from other projects, under other notices.

| stage | accept | reject |
| --- | --- | --- |
| K1 | 327 | 362 |
| K2a | 255 | 273 |
| K2b | 328 | 239 |
| K3 | 144 | 146 |

**Normal forms are compared up to the names of bound variables.** They are as
AnTT printed them; how our kernels print is §13 of the rules, and where the two
differ in more than names, the difference is to be looked at, not blessed.

Do not edit the files by hand. To make them again, from a checkout of Rattle:

```
python3 -I scripts/formica-import.py RATTLE/antt/fixtures tests/formica
```

It removes nothing, so look at `git status` for files that it no longer writes.
