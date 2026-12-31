# A heap in chunks, without large address spaces (design, 2026-12-31)

`TODO.md` §375 (the user's, 2026-12-31: "we may need to revisit the
memory management strategy; it seems we can't assume such large
addresses spaces"). A proposal, for discussion before anything is built.

## What there is

Each heap is one range of memory, every area at a fixed offset from its
base (`fixpt-heap`'s `heap.rs`, the layout's constants), chosen on
2026-09-26 (PLAN.md, "Regions that end": "a segmented heap in one
address range reserved up front"):

| area | 64-bit, words | 32-bit, words |
|---|---|---|
| two semispaces | 2 × 2^31 | 2 × 2^25 |
| arenas, reaps | 2^31 each | 2^21 each |
| nursery, with the native stack at its end | 2^30 | 2^22 |
| static area (an image's) | 2^30 | 2^24 |
| tables | 2^27 | 2^21 |
| code | 2^27 | 2^23 |
| **in all** | about 52 GB | about 820 MB |

A value's index is its address less the base; an area is a range of
indices; a semispace grows in place, so nothing moves when it does.
Natively the range is mapped (`MAP_NORESERVE` since 2026-12-19) and only
what is written is resident. On WebAssembly, which cannot reserve, it is
taken whole when the heap is made.

What that has cost:
- **It hid garbage.** Native semispaces grew past 35 M words the macro
  aligner made where nothing collects; on the web the largest semispace
  (2^25 words) filled (`DONE.md`, 2026-12-31).
- **It does not fit WebAssembly.** Three heaps live while the front end
  is checked: 2,867 MB of a 4 GB linear memory at the web's first start,
  where the native first start's peak is 186 MB in use (23.2 M words).
- **It needs the system's consent.** Linux's overcommit heuristic refused
  the range in a container; `MAP_NORESERVE` is ignored under strict
  overcommit (`overcommit_memory` 2), and a `ulimit -v` refuses it
  outright. A 32-bit native target has no 52 GB to give.

What must survive, measured before (PLAN.md, the same section):
- **The accessors' hot path**, an index into one slice of words. Behind a
  trait object they were 12–47% slower.
- **What machine code reads** (`fixpt-native`'s `State`): the generation
  table and the card table, each through a pointer biased so that an
  address indexes it; the allocation top and limit; the region table;
  `code_lo`, native code being at or past it.
- **An image loaded in place**, mapped from its file at the address it was
  made for (`FIXED_BASE`), not relocated, natively.

## The proposal

### One range for the process, committed a chunk at a time

`fixpt-memmgmt` gives the process one range of addresses that every heap's
memory is in:
- **natively**, a reservation with no access (`PROT_NONE`), which no
  overcommit policy counts, at `FIXED_BASE` where it can be; its size a
  setting, by default a few times physical memory. A chunk is made
  readable and writable when taken (counted then, as memory really used)
  and given back after (`madvise` and `PROT_NONE` again);
- **on WebAssembly**, the linear memory itself, from 0: chunks taken by
  `memory.grow` through `pages` and reused when given back, never
  returned to the browser (a linear memory does not shrink).

A value's index becomes its address over 8 (base 0 for every heap), and
every heap's words are the same view of the range. The accessors stay an
index into one slice; an index into a chunk not taken faults natively and
traps on WebAssembly past the memory's size: a bug either way, never a
silent read.

### Chunks, and two tables for the process

A chunk is 2^15 words (256 KiB): what is committed, owned by one heap, and
of one generation. Two tables for the whole process, indexed by address,
so machine code keeps its biased pointers:
- the **generation table**, a byte per chunk (`GEN_SHIFT` becomes 15):
  16 KiB on WebAssembly; natively one byte per 256 KiB of the range,
  reserved and committed a page at a time as chunks are;
- the **card table**, a byte per 512 words, as now, over the range:
  1 MiB on WebAssembly; natively committed with its chunks.

A chunk belongs to one heap, and heaps share no objects (a graph is copied
between them, `copy_graph_from`), so one table serves every heap; each
heap writes only its own chunks' bytes.

### Areas as chunks

- **The old space**, a list of chunks. A major collection copies into
  chunks it takes as it goes and gives back the ones it copied from: no
  second semispace held, and no largest size. The scan walks the to-space
  chunk by chunk. Promotion bumps within a chunk and takes another when
  one is full, a chunk's tail left unused, at most an object's size.
- **Large objects** (over a chunk): a run of chunks of their own, marked
  where they are and never copied, as reaps' are now (`regions.rs`).
- **Arenas, reaps, tables**: chunks already; taken from the shared
  allocator, not from areas of their own.
- **Runs**, where something needs contiguity:
  - the nursery, with the native stack at its end: one run, its size
    fixed when the heap is made, as now;
  - the static area: one run, the size of the image that made it;
  - natively, the code area: one run reserved and committed as it fills,
    so that the comparison with `code_lo` still tells native code. On
    WebAssembly, where nothing is native code, chunks.

### A budget of memory in use

The heap counts the words it has committed and has a limit, a setting
(an environment variable natively, an option of the page on the web): "the
heap is full" when a chunk would pass it, whatever is reserved. A major
collection comes when the old space has grown by a share of what the last
one left live, as now (`budget_from`), not when a semispace is full.

### Images

Natively the static run is placed where the image was made, at the same
offset of the range: the first heap to load an image takes those chunks,
as the first heap takes `FIXED_BASE` now, and an image loaded anywhere else
is relocated (`image_moves`). On WebAssembly it is relocated, as now.

## What it changes, and what to measure

- An area test that is a range of indices (about 190 uses of the layout's
  constants) becomes a lookup of the chunk's byte, which the barrier
  makes already.
- The old space's allocation takes a slow path at each chunk's end; its
  collection walks a list of chunks.
- Bigger objects than a chunk are never copied.
- Measured against now: the front end's self-compile (the `fixpoint`
  test), the first start natively and on the web, the full suite; the
  web's memory at its first start (2,867 MB now).

## Steps, each with the full suite

1. **The range, chunks and tables in `fixpt-memmgmt`**; indices absolute
   (base 0). The heap still one run of chunks, laid out as now:
   mechanical, and measured alone.
2. **The old space in chunks**; the semispaces gone.
3. **Arenas, reaps and tables from the shared allocator**; the nursery,
   static and code areas runs of the size they need.
4. **The budget of memory in use.**
5. **WebAssembly**: the 820 MB a heap gone; the first start measured.

## To decide

1. A chunk of 2^15 words (256 KiB): smaller wastes less at chunk ends and
   gives back memory sooner; larger makes the tables smaller and the slow
   path rarer.
2. The native range's default size, and its setting's name.
3. Large objects never copied: a choice of the collector's, as reaps'
   are; or copied as now, in runs.
4. Natively, whether to keep the range at `FIXED_BASE` (images in place),
   or relocate every image and place the range anywhere.
