# Cost predictions: stating how much, and saying so when it stops holding

Design note, 2026-12-19, for review before the front end changes
(`TODO.md` §366). No code has changed yet. The user's brief, in short:
code written when its inputs were small assumes things about their size
that it never states (a linear scan inside a loop, say). The inputs grow,
the assumption silently stops holding, and we find out much later from
an asymptotic blowup. **The two goals, and the only ones:**

1. every such assumption is stated where it is made;
2. a run that breaks one says so, at the site, with blame.

**What "cost" means here, on purpose only partly** (the user's,
2026-12-19: "Cost prediction. Let's keep the notion of cost semi
abstract"). A cost prediction bounds a count that stands for cost: how
many elements a parameter holds, how many times a loop goes round. It
has no units, no weights per operation and no model of time, and a
report says "observed at least 256", nothing more. That is all the two
goals need, since a blowup shows first as a count that grew. Leaving
cost abstract keeps room to bound other counts later (allocations,
messages, bytes) under the same syntax, the same check mode and the same
blame, without settling now what they are.

Everything below is aimed at those two, and at an end-to-end demo of
them by the shortest route. Section 9 lists the open questions, each with
what I recommend.

## 0. In brief

- **A prediction is an upper bound, written where the assumption is
  made:** on a loop, or on each collection constructor in a parameter's
  type, one per level. `#:at-most E`, optionally named with `#:of-size n` so
  later predictions in the same function can use it. `#:at-least E` is
  reserved for a lower bound and not implemented.
- **`E` is an FX-26 expression the checker shows `pure`**, over
  constants and the names bound so far. Nothing else can be reached:
  calling a global reads it, which is not `pure`.
- **A prediction is not part of the type.** Types compare as if it were
  not there. It is a stated expectation, not a proof, and nothing static
  is refused because of one.
- **`fixpt check --cost-predictions lint`** lists every loop and every
  collection level of a parameter that has none; **`--cost-predictions
  strict`** makes each one an error.
- **`--check-cost-predictions`** (on `run`, `eval`, `test`) counts, by a
  counter each loop activation passes to its own recursive calls. Off, the
  predictions are erased before lowering: nothing is emitted, so they
  cost nothing. On, each loop activation counts its iterations, and each
  parameter's levels are counted *as the code walks them* (at entry where
  length is O(1)), so checking adds no pass over the input. A walk in
  another of the program's procedures counts too: a level is followed
  into the procedures it is passed to, however deep, by a hidden
  argument those procedures take in check mode (§4.3).
- **Observed is compared with predicted by bit length**: a report only
  when `bitlen(observed) > bitlen(predicted) + k`, `k` 1 by default
  (`--cost-prediction-bits K`). With `k` = 1 a prediction of 64 reports at 256.
- **Blame has two rules.** An oversized argument is the *caller's* fault,
  and the report names the call. A loop that runs past its prediction,
  evaluated at the sizes its inputs actually had, is the *enclosing
  function's* fault.
- **A prediction may also read a *cost prediction context*** (§2.7): a value
  set around a computation, `(with-cost-prediction-context ((batch e)) body)`, that any
  prediction beneath it can name, however deep. No program code can read
  it. In check mode it is a continuation mark (§4.6); off, it is gone.
- **A size may be a *cost measure*** (§2.8): ghost state kept per value,
  made by constructors and changed by mutators, each saying how, so a
  tree's depth or a user datatype's size can be predicted without any
  walk to measure it. Proposed; its questions are §9, Q13 to Q15.

## 1. What FX-26 has already, and why this is not that

**Sizes** (`docs/research/sizes.md`; `docs/fx26.md`, "Sizes"). `(nlist T
n)`, `(narrayof T n R)` and `(nat n)` carry an exact size, with size
binders `(n size)`, linear arithmetic and facts learned in branches. They
are proofs: the checker refuses what it cannot show. They live only on
frozen lists, arrays and naturals.

A prediction differs on every axis that matters here:

|                | sizes (`nlist`, `(n size)`)        | cost predictions                          |
| -------------- | ---------------------------------- | ----------------------------------------- |
| what it says   | exactly `n`, proved                | at most `E`, expected                     |
| checked        | statically, or refused             | at run time, in check mode only           |
| arithmetic     | linear                             | any `pure` expression (`(* n n)`, `expt`) |
| on             | frozen lists and arrays, naturals  | any collection, mutable too, and loops    |
| when it fails  | the program does not compile       | a report at the site, with blame          |

The two should stay separate. Making sizes softer would cost them their
soundness, and making predictions provable would bring back the burden
the brief avoids: a prediction must be cheap to write for code nobody
will prove anything about.

**Specifications** (`docs/fx26.md`, "Specifications"). `requires`,
`ensures`, `assert` and `assume` are propositions that must hold, and a
failure fails the run. A prediction is weaker on purpose. A run that
breaks one keeps going, because the program is still correct, only slower
than its author expected.

**Reistad and Gifford, LFP '94**, static dependent costs, FX's own cost
estimates in terms of sizes (*from memory*). They worked out costs
statically from size annotations. Here the author writes the bounds and a
run checks them. A later static estimate could read the same annotations.

**Blame** (`docs/research/failure-and-blame.md`, §6). That note's two
causes have the same shape as this note's: the consumer assumed more than
it was promised, or the producer promised more than it gave. A
parameter's prediction is a precondition the caller must keep. A loop's
prediction is the enclosing function's promise about its own behaviour.

## 2. Syntax

### 2.1 The clause

```
prediction ::= ["#:of-size" name] "#:at-most" expression
             | "#:of-size" name                 ; names a size, bounds nothing
             ; reserved, refused as not yet implemented:
             | ["#:of-size" name] "#:at-least" expression ["#:at-most" expression]
```

Keywords, written last in the form they qualify, as `#:at` on a
`sumof` and `#:show` on a binder already are (`docs/fx26.md`, "Sums and
products in a place"; `TODO.md` §359). They read as English ("a list of
ints, of size n, at most 64") and leave room for `#:at-least` beside
`#:at-most` without a new shape. `#:of-size` is the user's spelling
(2026-12-19): it says that the name stands for a size, not for the
variable a loop steps through. Alternatives are in §9, Q1.

### 2.2 On a parameter's type, one per level

On every collection constructor in a formal parameter's type, inside the
constructor, after its region:

```scheme
(define total
  (subr pure
        ((rows : (listof (listof int acyclic #:of-size m #:at-most 16)  ; each row
                         acyclic #:of-size n #:at-most 1000)))          ; the rows
        int)
  …)
```

The outer list gets a bound and so does every inner list, each written
on its own constructor. The constructors that take one are those whose
values are collections: `listof`, `nlist`, `arrayof`, `narrayof`,
`flatarrayof`, `stringof` and `string`, `bytevectorof`, `utf8`, the views
`bytes` and `str`, `mapping`, `eqtable`. `pairof`, `ref` and the
others are not collections. A bare `string` is a base type, so the
prediction there is written `(string #:at-most 80)`, a form allowed only
with a prediction (§9, Q2).

They are allowed where the brief says, in a **formal parameter's type**:
in a `subr`'s parameter list (named or not), and in a `lambda`'s
`(x T)`. The signature is the better place, because callers see it there
(`,help`, `fixpt check --reps`). A prediction written in a `define-type`,
a result type, or a `let`'s `the` is refused: "a cost prediction is
written on a parameter's type". A type alias used as a parameter's type
takes no predictions, since the alias is not written per parameter. To
predict, write the constructor out, or see §9, Q3.

### 2.3 On a loop

FX-26 has no `do` or `for`. Its loops are of two kinds, and both take a
prediction:

**A recursive binding.** A `define`, `define*`, `define-rec` member or
`letrec` binding of a `lambda` that calls itself, or a group that calls
each other. The group is a strongly connected part of the program's
call graph, found from the calls written by name. So a cycle through
several global procedures, or through a global and a local helper, is
one loop, whatever forms bind them. A prediction on any member binding
is the group's. Two members with different predictions are refused in
the first version ("one loop, two predictions"). It is a loop *over a
collection* when some recursive call
passes, for a parameter of collection type, an argument that mentions
that parameter (`(cdr l)`, or `(remove-multiples (car l) (cdr l))` as in
`primes.fx`), or when it steps a natural that indexes a collection
(`array-ref`, `string-ref` or `bytevector-ref` of it, with `(+ i 1)` or
`(- i 1)` passed on). This is a syntactic test, not the termination
checker's. A walk of a `(listof T @heap)` has `spin` and descends
nothing the checker can prove, but it is still a loop over a collection.
The prediction goes between the type and the `lambda`:

```scheme
(letrec ((scan (subr pure (int (listof int acyclic)) bool)
           #:at-most 64
           (lambda (x l) (if (null? l) #f (if (= x (car l)) #t (scan x (cdr l))))))) …)
(define* append2 (subr … (ints ints) ints) #:at-most n (lambda (xs ys) …))
```

```
rec-binding  ::= "(" name type prediction* lambda ")"          ; letrec, define-rec
definition   ::= "(" "define" name type prediction* expression ")"
               | "(" "define*" name type prediction* lambda ")"
```

**A call of a standard operation that walks a collection**: `append`,
`reverse`, `list-length`, `list->array`,
`array->list`, `equal?`, `mapping-for-each`, and the copies
`string-append`, `substring`, `string-copy`, `string->list` and
`list->string` (the list is `predict::WALKING_OPERATIONS`). These are loops whose bodies are in the runtime,
and they are the commonest hidden linear pass. The prediction goes last
in the call:

```scheme
(if (member x seen #:at-most 64) seen (cons x seen))
```

That `#:at-most` is accepted only on the walking operations. On any other
call it is refused: "only a loop or a parameter takes a cost prediction".
A call of a user procedure takes none, because its loops carry their own
and the caller's assumption is the callee's parameter prediction.

### 2.4 Names

`#:of-size n` binds `n`, as an `int`, for the predictions after it in the same
function: the parameters' left to right, each constructor's outer before
inner, then the loops in the body, including those of local procedures
written inside it. `n` is in scope only in predictions, not in code.
What it stands for:

- on a parameter's outer level, that argument's size;
- on an inner level, the largest size of any collection at that level
  (so `(* n m)` bounds a walk of every row);
- on a loop, see §9, Q5. My recommendation is to parse it and give it
  meaning later.

### 2.5 What `E` may be

`E` is checked as an FX-26 expression of type `int` with expected effect
`pure`, in the standard environment plus the names in scope. A negative
value counts as 0. That rule is the brief's "over constants and those
names" with nothing added. It is checked as its top-level form is, just
before it, and is not macro-expanded (`CLAUDE_CHOICES.md` 276-279). A user global is unreachable, because calling
it has `(read (globals f))`. A procedure that may not end is too, because
`spin` is not `pure`. The refusal uses the checker's usual wording:

```
fixpt: dedup.fx:4:52: a cost prediction must be pure, and this reads (globals limit)
```

### 2.6 What a prediction is not

It is not part of the type. `(listof int acyclic #:at-most 64)` and
`(listof int acyclic)` are the same type: equal, mutual subtypes, and
printed without the prediction by every message except `,help` and
`--reps`. It is carried on the AST beside the type (on the `subr`'s
parameter, the binding, the call), never in `Ty`. Then no part of
the checker, solver, cache or fasl format changes meaning, and the
`.fasl` and facts caches need only learn to skip it.

### 2.7 Cost prediction context

Some bounds depend on something the function is not passed: a batch
size chosen three callers up, or a limit a whole phase of the program
works under. `#:of-size` names only reach the function's own inputs.
A **cost prediction context** reaches further (the user's, 2026-12-19: "We
might indeed need access to that further contextual info. Maybe we need
it framed as ghost state/parameters: things that the logic cannot read
nor depend upon, but the timing prediction expression can").

```scheme
;; declared once, at the top level or in a module
(define-cost-prediction-context batch nat)

(define flush-all
  (subr … ((jobs : (listof job acyclic #:of-size n #:at-most 100000))) unit)
  (lambda (jobs)
    (with-cost-prediction-context ((batch 512))   ; set around a computation
      (run-batches jobs))))                       ; nothing in between mentions it

(define drain
  (subr … ((q : (listof job acyclic))) unit
        #:reads-cost-prediction-context batch)    ; its predictions read `batch`
  #:at-most batch
  (lambda (q) …))
```

```
top-form   ::= … | "(" "define-cost-prediction-context" name type ")"
expression ::= … | "(" "with-cost-prediction-context"
                       "(" ("(" name expression ")")+ ")" body ")"
subr       ::= "(" "subr" [conv-form] effect "(" subr-param* ")" type
                   ["#:reads-cost-prediction-context" name+] … ")"
```

The rules:

- **Who can read it.** A context's name is visible only in prediction
  expressions, and in the expressions that set contexts. The checker
  refuses it anywhere else: in code, and in specifications (`requires`,
  `ensures`, `assert`, `assume`) too, so the logic can neither read it
  nor depend on it. `#:of-size` names are already scoped this way, and
  in that sense they are the context an argument's size supplies.
- **Who reads it, said in the signature.** A procedure whose predictions
  name a context lists it with `#:reads-cost-prediction-context`, so callers and `,help`
  see the dependency, though nothing in between mentions it. A
  prediction naming a context its procedure does not list is refused.
- **One direction only.** The expression that sets a context is checked
  `pure`, of the declared type. It may read program values in scope (a
  variable, a natural, an O(1) length, `#:of-size` names already known),
  but nothing in the program can read the context back. So a context
  can change what is reported and never what is computed. It may not
  walk a collection (`length` of a list): that would add a pass over the
  input in check mode.
- **Scope.** The innermost `with-cost-prediction-context` of a name wins, and leaving
  its body restores the outer one. A captured continuation carries the
  context it was captured under. A process (`spawn`, `par`) starts with
  none (§9, Q12).
- **Not set.** A prediction that reads a context no enclosing
  `with-cost-prediction-context` sets is undecided: nothing is reported, the exit summary
  counts it, and the lint lists each `#:reads-cost-prediction-context` procedure reached
  with no setting on some path it can see.
- **Erased.** Without `--check-cost-predictions`, `with-cost-prediction-context` is its body
  and the rest is dropped. Its type and effect are its body's in either
  mode, since the checker never sees what check mode adds.
- **Blame.** A loop that breaks a bound read from a context is still the
  enclosing function's fault: it stated a bound given the context it was
  handed. The report gives the context's value and where it was set, so
  a reader can judge whether the setting was wrong instead:

```
fixpt: cost prediction broken: jobs.fx:31:5, loop `drain`
  predicted at most batch = 512 (10 bits); observed at least 2048 (12 bits); k = 1
  context: batch = 512, set at jobs.fx:12:7, in `flush-all`
  blame: `drain`: the loop runs past the bound it states
```

### 2.8 Measures, kept as ghost state

A size is fixed by the constructor it is written on (§2.4): a list's
length, a mapping's entries, the longest collection at an inner level.
Nothing measures a tree's depth, a user datatype, or a sum of sizes,
and a measure computed when wanted (`tree-depth`) would walk the value,
which check mode must never do. A **cost measure** is kept up to date
instead, as the value is made and changed (the user's, 2026-12-19: "I
suspect we could maintain it like ghost state: imperative methods would
say how to update it").

The sketch below is illustrative; its spelling is not settled (§9, Q13
to Q15).

```scheme
;; declared beside the type, by the code that knows its representation
(define-cost-measure depth tree)

;; a constructor says what its result's measure is, from its parts'
(define node
  (subr pure ((l : tree) (v : int) (r : tree)) tree
        #:cost-measure-of-result (depth (+ 1 (max (depth l) (depth r)))))
  …)

;; a mutator says what a measure becomes, from the measures before the call
(define vec-push!
  (subr (write r) ((v : (vec r)) (x : int)) unit
        #:cost-measure-after (size v (+ (size v) 1)))
  …)

;; a client names the measure in its prediction
(define find
  (subr pure ((t : (tree #:measured-by depth #:of-size d #:at-most 40))
              (k : int))
        bool)
  #:at-most d
  …)
```

The rules:

- **Who can read it.** As for a cost prediction context (§2.7): a
  measure is read only by predictions and by the clauses that update
  measures. Code and specifications cannot, so it can change what is
  reported and never what is computed. `ghost` is not its name in the
  syntax, since `TODO.md` §362 uses that word for state the verifier
  does read; a measure is ghost state in the other sense, read by
  nothing that decides.
- **Who updates it.** A constructor computes its result's measure from
  its parts' measures, which are already known, so each update costs
  O(1) and no measure ever walks a value. A mutator states what a
  measure of an argument becomes, from the measures before the call.
  An update clause is checked `pure`, over its procedure's parameters'
  measures and O(1) facts about them (an integer argument, a length
  read at O(1)).
- **Built in for the standard collections.** A list's length, an
  array's, a mapping's entries: the measures §2.4 names, kept by the
  standard operations themselves. A list's length kept this way is
  known exactly at entry, so a comparison need not wait for a walk to
  count it (§4.3, §4.4).
- **Where it lives.** In check mode, in a weak table keyed by the value,
  so a value's layout is the same with check mode on and off. Without
  `--check-cost-predictions` the clauses are erased and nothing is kept.
  A hidden field in each object would be faster, and could come later
  for a type that asks for it.
- **A value made where no clause ran** (by code that does not update
  the measure, or before check mode reached it) has an unknown measure:
  its predictions are undecided, counted in the exit summary as an
  unset context is (§2.7), and the lint lists the constructors and
  mutators of a measured type that have no clause.
- **A wrong update costs only the report.** Since nothing that computes
  reads a measure, a wrong clause gives a wrong report, never wrong
  code. A debug option could recompute a measure now and then, by a
  walk, and say where it disagrees.
- **Blame** is as for sizes (§4.5): an argument whose measure is past
  its bound is the caller's fault; a loop past a bound stated in a
  measure is the enclosing function's.

## 3. Missing predictions: lint and strict

`fixpt check --cost-predictions lint FILE` lists, one per line, every site
that could take a prediction and has none:

```
primes.fx:19:40: no cost prediction: parameter `l` of `sieve`, the list (listof int @heap)
primes.fx:21:15: no cost prediction: loop `remove-multiples`, over its parameter `l`
nqueens.fx:10:3: no cost prediction: loop `append2`, over its parameter `xs`
```

and then a count. The exit status is 0. `--cost-predictions strict` makes each
one a checker error, with the same text, so the program is refused.
`fixpt run`, `eval` and the REPL take the same flag. The default is
neither, so nothing is listed.

A site, in either mode, is: each collection constructor, at every level,
in each formal parameter's type of each procedure the program defines,
and each loop as §2.3 defines it. A `#:of-size n` with no bound counts as
missing. Code from the standard environment and the prelude is not
listed (§9, Q8). A loop over an integer range that builds a collection
(`interval-list` in `primes.fx`) is not over a collection and is not
listed, though it may take a prediction (§9, Q7). As built (`CLAUDE_CHOICES.md`
281-286): the lint reads the text of the file given, its macros not
expanded, so neither a module it loads nor a loop a macro writes is
listed; a loop is over a collection when a call in it takes a
collection parameter apart or steps an index into one.

## 4. Check mode

### 4.1 Off is free

Without `--check-cost-predictions`, lowering drops every prediction, and
`fixpt check` has checked each `E` and thrown it away. Lowering then
emits exactly what it emits today, which a test asserts byte for byte:
the lowered Scheme and the compile listing of a program with predictions
are the same as of the program with them deleted.

As built (`CLAUDE_CHOICES.md` 287-296): check mode runs on `rs-scheme-vm`
only. The test of this section compares the lowered Scheme, not the
compile listing. A walking call is checked by measuring its arguments
before it walks. Q6 is built (`CLAUDE_CHOICES.md` 297-300) with the
call's mark as the hidden argument; a loop walks a position only if
every iteration takes it apart there; a loop's iterations pass on no
records yet; inner levels are not counted yet. Each walking operation
is measured by what it walks (301): whole walks before the call,
`substring` by its span, `equal?` after it, by how far it compared; a
level's kind (list, array, string, mapping) is found from its type.
`member`, `assoc` and their kin are not FX-26 operations, and are not
listed.

### 4.2 Counting a loop

An **activation** of a recursive binding is a call into its group from
outside the group. Its **iterations** are the calls back into the group
made before the activation returns. A walk of a list of length L makes L
of them, since the call that finds `nil` makes none. A walking
operation's iterations are the elements it visits, which it reports
(`member` stops early and counts only those it visited).

Which calls are iterations is read from the text: a call, by name, of
one of the group's procedures from inside the group's own bodies. Any
other call of the group starts an activation.

In check mode each activation's entry makes **one mutable counter**, and
a reference to it is passed along with the loop's own arguments to every
call in the group. Each iteration adds one to it and compares it with a
**threshold** fixed at entry (§4.4), so the cost per iteration is one add
and one compare. Most loops never reach the threshold, and then no
report is made. One counter per activation, not a count passed by value,
because a recursion may branch: `leaves` in the README recurs on both
`car` and `cdr`. A count passed down each branch would never see the
calls made in the branches beside it, and the total would come out short.

Where every recursive call in the group is a tail call, so the
activation is a straight line of calls, a count passed by value is
exact. There lowering passes an integer instead of the counter's
reference, and allocates nothing. That is an optimization, the same
counts either way, and tail calls stay tail calls in both forms.

### 4.3 Counting a parameter, lazily

The brief: "count elements as the code traverses each level (at entry if
length is O(1)), so checking never adds a pass over the input." A
parameter level is counted by the traversals the function already does:

- **O(1) length** (arrays, strings, bytevectors, views, mappings): the
  length is read at entry for the outer level. For an inner level, it is
  read when the code takes an element of the outer level (`array-ref`,
  `car`, `mapping-ref`) and the element is bound to a variable or passed
  on.
- **Lists**: a loop whose argument at activation is the parameter (or,
  for an inner level, a variable bound to an element of it, as in
  `(car rows)`) counts that level by its iterations. A walking operation
  applied to it counts it too. The count is a lower bound on the size,
  and exact if the walk reached the end. A level the code never walks is
  never counted and never reported. That costs nothing, and since an
  upper bound is only broken by a count, nothing wrong is reported.

Which value belongs to which parameter level is found statically, through
variables bound directly to a parameter, to an element of one, or to a
tail of one.

**Level records.** At an activation's entry, each predicted level of its
parameters gets a record: the level's threshold (§4.4), the largest count
any walk of it has reached, and the caller's site, read from the mark
(§4.5) once, at entry. Walks report to a record by the largest count,
never by the sum. Walking a list twice is twice the work, but the list
is no longer, and a size is what the prediction states. The same holds
for an inner level, where each inner collection is its own walk and the
record keeps the longest.

**Following a level into other procedures** (§9, Q6, decided: in the
first version). If `f` passes its parameter to a helper `g` that walks
it, `f`'s prediction is checked by `g`'s walk, and so on through any
number of procedures. Three pieces:

- **Walk summaries.** For each procedure of the program, which of its
  parameters' levels it walks: by a loop of its own, by a walking
  operation, or by passing the level to a procedure that walks it. These
  are computed once, over the call graph, to a fixed point. So they hold
  for a level passed around a recursive cycle of procedures as well as
  down a chain, and they are found by the same analysis that finds the
  loops (§2.3).
- **A hidden argument.** In check mode, a procedure whose summary says
  it walks a level of a parameter takes, for each such level, one more
  argument: the list of records its walks of that level report to. A
  caller passing a level of its own that has a record, or a level it
  was handed records for, passes them on, adding its own record if it
  has one. Every other caller passes the empty list. Which procedures
  take the argument depends only on the callee's summary, never on who
  calls it, so in check mode each procedure has one calling convention.
  The walking operations' counting twins (§7, step 4) take it too.
- **The walk's check.** A loop walking such a level compares its
  activation's count against each record's threshold as well as its
  own: one more compare per record per iteration. When the walk ends it
  updates each record's largest count. The list is usually empty or has
  one record, since it has one only for each enclosing activation that
  predicted the level.

A report from a record blames the caller in the record, as §4.5 says, and
also names where the walk that broke it was. A procedure reached only
through a value (passed as an argument, kept in a data structure) has no
summary at the call. It is passed nothing, and its walks count only
against its own predictions.

This is also what makes general recursive loops cheap to support later.
The counter of a loop that is a cycle through several procedures (§2.3)
travels around the cycle by the same means, as an argument those
procedures take in check mode. Off, none of it exists: no summaries are
used, no argument is added, and lowering emits what it emits today.

### 4.4 Comparing

`bitlen(v)` is `integer-length`: 0 for 0, 7 for 64, 8 for 255, 9 for
256. Observed `o` breaks predicted `p` when `bitlen(o) > bitlen(p) + k`.
`k` defaults to 1, is set with `--cost-prediction-bits K`, and is the same
everywhere in a run. Each prediction becomes one threshold `t =
2^(bitlen(p) + k)`, the least count that breaks it, so a check is `count
>= t`. With `k` = 1: a prediction of 64 reports at 256, one of 1000
reports at 2048, one of 0 reports at 2.

When `E` can be evaluated at entry, the threshold is computed there. That
covers constants, names bound to O(1) sizes, and names whose level is
already counted. When `E` names a size not yet known (a list parameter's
`n` that this very loop is about to walk), the loop counts without a
threshold, and the comparison is made when `n` becomes known: when the
walk of `n`'s level ends, or when the loop's activation returns. If `n`
is still unknown when the activation returns (a walk that stopped
early), `E` is evaluated at what is known, each name at its count so far,
a lower bound. A prediction is read as nondecreasing in its names, which
every one I can think of is. So a loop within `E` at the lower bounds is
within it at the true sizes, and nothing is reported. Only a loop that
breaks `E` even at the lower bounds, when a true size is still unknown,
goes undecided: no report, counted in the exit summary. This is what
keeps the second
blame rule honest. A loop predicted `#:at-most n` is compared against the
`n` its input actually had, never against `n`'s own prediction.

### 4.5 Reports, and blame

Reports go to standard error. The run carries on and its exit status is
unchanged (§9, Q9). A site reports the moment a count reaches its
threshold, so a report is made at the site even if the walk never ends,
and says "at least". Each site reports only the first time it breaks.
The exit summary gives, for each site that broke, how many times and the
largest final count.

**A parameter: the caller's fault.**

```
fixpt: cost prediction broken: dedup.fx:19:31, parameter `l` of `member?`, the list
  predicted at most 64 (7 bits); observed at least 256 (9 bits); k = 1
  blame: the caller, `dedup-b`, at dedup.fx:24:30
```

When the walk that broke it is in another procedure (§4.3), a fourth
line says where:

```
  counted by: loop `sum-from` in `sum-list`, at total.fx:8:5
```

The caller's site comes from a continuation mark. In check mode, a call
whose callee's *static* type carries a parameter prediction is wrapped,
in lowering, in `(with-continuation-mark %cost-prediction-site 'SITE call)`.
The callee reads the mark once, at entry, into its level records
(§4.3), so a report found by a walk in another procedure, or after the
callee has tail-called on, still names the right caller. The cost is
one frame entry and one read per such call, and nothing per iteration. A recursive call is
a caller like any other, so a recursion that passes itself an oversized
argument blames the recursion's own site, which is the function's own
fault, as it should be. A call through a value whose static type carries
no prediction (the procedure was passed where a plain `subr` was
expected) reports "the caller: not known (called through a value of type
… which states no prediction)" (§9, Q4).

**A loop: the enclosing function's fault.**

```
fixpt: cost prediction broken: pairs.fx:6:5, loop `go` in `pairs`
  predicted at most n = 300 (9 bits); observed at least 1024 (11 bits); k = 1
  blame: `pairs`: the loop runs past the bound it states in terms of its inputs
```

The loop is compared with its prediction evaluated at the sizes its
inputs actually had (§4.4). If an input was itself oversized, that
parameter's report has already blamed the caller, and the loop's own
report happens only if the loop also broke the bound for the input it
really got. A constant prediction (`#:at-most 64`) depends on no input,
so breaking it is always the enclosing function's fault: it assumed
something about its own work that turned out false.

The enclosing function is the innermost `define`d or `define*`d global,
or module item, that holds the loop. A loop in a local `lambda` blames
the global that holds it, and names the local in the site line.

### 4.6 Cost prediction context, as continuation marks

In check mode, contexts are continuation marks (`docs/fx26.md`, "Control,
typed": "a mark key is a location in the dynamic context"). The
conditions library already keeps its handler stack in one
(`prelude-control.scm`), and the caller's site for blame (§4.5) is one
too, under another key.

- `define-cost-prediction-context` makes one private mark key per context.
- `(with-cost-prediction-context ((batch e)) body)` lowers to `(with-continuation-mark
  K_batch (cons e 'SITE) body)`: the value, and where it was set, for the
  report.
- A procedure that lists `#:reads-cost-prediction-context batch` calls `(%first-mark
  K_batch #f)` once, at activation entry, and computes the thresholds
  that need it there. Iterations pay nothing. No mark found means
  undecided (§2.7).
- The keys are private, so the program's own marks are untouched, and
  the marks are added by lowering, after checking, so no effect or type
  changes.

Marks give the scoping §2.7 asks for with no more machinery. The
innermost mark wins, and the stack restores the outer one when the body
returns. A mark set in tail position replaces its frame's mark for that
key instead of pushing one, so a loop that sets the context each time
round runs in constant space and its tail calls stay tail calls. A
captured continuation carries its marks.

The cost to watch: `%first-mark` walks frames until it finds the key,
so a read costs the distance to the setting. Once per loop activation
that is small. A deep recursion that is not a loop, reading the context
at every call, could make it quadratic. If that shows up, a procedure
that has read the context passes the value to its callees that list it,
as a hidden argument, the way level records travel (§4.3), and they
skip the read.

`rs-scheme-vm` has marks, so the first version needs nothing new there.
Each other machine needs them before it supports check mode (§9, Q10).

### 4.7 Checked by fuel

At the user's request (2026-12-20), a second check mode samples the
machine's fuel instead of counting: `--check-cost-predictions
--cost-prediction-fuel N`. The runtime reads its step count (`%steps`,
`Vm::steps`, one per bytecode instruction) as each predicted loop starts
and ends, and charges the loop its *own* steps: its run's, less the
whole of each predicted loop it started, which each adds to it through
a continuation mark as it ends. The question is only whether a loop
exceeded its predicted budget: a loop bounded by `p` has a budget of `N`
steps for each of `p + 1` iterations, the last finding the end, and past
that by `k` bits it is reported, blaming the procedure, as a loop past
its bound is. `N` is given out of band, by the user ("an out-of-band
provided parameter"); the mode makes no estimate of how steps relate to
sizes (the user's, 2026-12-20: "detect loops that have exceeded their
predicted budget. Not to try to garner estimates of how fuel relates to
size").

The sizes a bound names are measured once, as the loop starts, before
the first sample; that and the check after the last sample are neither
the loop's steps nor its caller's. Nothing else is instrumented: no
counters, records or marks on calls. So it checks loops' predictions
only; parameters' and walking calls' are left to the counting mode, as
fuel measures no sizes and a primitive's walk is one step.

What it sees that counting does not: a cost no prediction states. A loop
whose body calls an unpredicted scan of its input exceeds its budget
though its iterations are within their bound
(`tests/programs/predict/fuel-cases.fx`: `hidden` uses 446868 steps of a
budget of 6432; `charged`, whose scan states its own prediction, stays
within its own). On the corpus, with `N` = 64 and `k` = 1, no loop
exceeds its budget; 13 queens at 10 runs in 9.8 s, against 21 s counted.

## 5. The demo

`crates/fixpt-fx26/tests/programs/predict/dedup.fx`, run by a test with
`--check-cost-predictions` and its standard error compared with a golden file:

```scheme
;; Keep the first of each int, in order. Written for inputs of a few dozen.

;; A: the scan is a local loop; its prediction, 64, is a constant.
(define dedup-a
  (subr pure ((xs : (listof int acyclic #:of-size n #:at-most 100000))) (listof int acyclic))
  (lambda (xs)
    (letrec ((seen? (subr pure (int (listof int acyclic)) bool)
                #:at-most 64                                   ; ← the assumption
                (lambda (x l) (if (null? l) #f (if (= x (car l)) #t (seen? x (cdr l)))))))
             (go (subr pure ((listof int acyclic) (listof int acyclic)) (listof int acyclic))
                #:at-most n
                (lambda (l seen)
                  (if (null? l) (reverse seen)
                      (go (cdr l) (if (seen? (car l) seen) seen (cons (car l) seen))))))))
      (go xs nil))))

;; B: the scan is a procedure of its own; the assumption is its parameter's.
(define member?
  (subr pure ((x : int) (l : (listof int acyclic #:of-size m #:at-most 64))) bool)
  #:at-most m
  (lambda (x l) (if (null? l) #f (if (= x (car l)) #t (member? x (cdr l))))))
(define dedup-b …)    ; dedup-a's `go`, calling `member?` for `seen?`

;; C: the input itself grows past what dedup states.
(define distinct (subr pure ((k : nat)) (listof int acyclic)) …)   ; (0 1 … k-1)
(define repeats  (subr pure ((k : nat)) (listof int acyclic)) …)   ; k ints, 10 values
… run each of A and B on (distinct k) for k = 16, 64, 256, 512, 1024, 4096,
… then dedup-a on (repeats 300000): long, but each scan stays under 10
```

What the run must show:

- 16, 64 and 256 report nothing. At 256 the longest scan is 255
  elements, 8 bits, within 7 + 1.
- At 512, A reports once: loop `seen?` in `dedup-a`, predicted at most 64,
  observed at least 256; blame `dedup-a`.
- At 512, B reports once: parameter `l` of `member?`, predicted at most
  64, observed at least 256; blame the caller, `dedup-b`, at the call.
  `member?`'s own loop, `#:at-most m`, never reports, because it never
  walks more of `l` than `m`.
- 1024 and 4096 add nothing new (one report per site); the summary
  counts them.
- C reports parameter `xs` of `dedup-a`, predicted at most 100000 (17
  bits), observed at least 262144 (19 bits), as `go` walks it; blame the
  caller, at the top-level call. `seen?` reports nothing new.
- D, `total-of`, predicts its parameter `#:at-most 64` and never walks it
  itself: it calls an unannotated `sum-list`, which calls the loop
  `sum-from`. On 512 ints it reports parameter `xs` of `total-of`,
  observed at least 256, blame its caller, counted by `sum-from` in
  `sum-list`. This shows a level followed two procedures deep. The lint
  lists `sum-list`'s and `sum-from`'s parameters as missing predictions,
  as it should.
- The whole run takes seconds: the largest quadratic case is 4096
  distinct ints, about 8 million scan steps.
- Without `--check-cost-predictions`, the same program prints only its
  answers, and its lowered code is the same as with the predictions
  deleted.

A and B are the same assumption reached from both sides, and both blame
`dedup`. C shows the caller blamed. D shows a prediction kept across
procedures. A fifth case, `pairs.fx` (a loop
predicted `#:at-most n` that is really quadratic), shows the second rule
with a bound in terms of the input.

As built: A to D run as described, at sizes up to 2048, with C stating
10000 and running 40000, to keep the test short (`CLAUDE_CHOICES.md`
292); `check-cases.fx` is `pairs.fx` (296).

## 6. Corpus programs to annotate

Five, chosen because each has a pass inside a pass that holds only
while an input stays small. In each one, every site the lint lists is
annotated. The numbers come from the benchmark's own inputs, with room
to spare. Each must pass `--cost-predictions strict`, and must report
nothing under `--check-cost-predictions` on its own input:

| program                       | the assumption                                                     |
| ----------------------------- | ------------------------------------------------------------------ |
| `scheme-bench/primes.fx`      | `remove-multiples` walks the rest of the list once per prime       |
| `scheme-bench/nqueens.fx`     | `append2` and the `ok?` walk, per placement                        |
| `scheme-bench/deriv.fx`       | the expression's operand lists are short                           |
| `scheme-bench/string.fx`      | string lengths grow by doubling, each a copy                       |
| `tests/programs/bench/lists.fx` | the region-list walks                                            |

`primes.fx`, as it would read:

```scheme
(define* sieve (subr (maxeff (read @heap) (alloc @heap) spin)
                     ((l : (listof int @heap #:of-size n #:at-most 1000))) ints)
  #:at-most n
  (lambda (l)
    (letrec ((remove-multiples (subr (maxeff (read @heap) (alloc @heap) spin)
                                     (int (listof int @heap #:at-most n)) ints)
               #:at-most n
               (lambda (n l) …)))
      …)))
```

Then running it on `(primes<= 100000)` reports the caller of `sieve`,
which is the change in input the program was never written for.

As built (`CLAUDE_CHOICES.md` 306-308): all five are annotated, pass
strict, and report nothing in check mode on their own inputs. `sieve`
states `#:at-most numbers`, its list's size, as sketched, and
`nqueens.fx`'s `my-try` 4 to the `queens` it places. Both lists are
measured by a tail handed to a walk in the loop's first iteration
(choices 309 and 310). `primes.fx` at 5000 reports the caller of
`sieve` for its list, and `sieve` for `remove-multiples`' list; `string.fx` at 4000000 reports each copy, blaming `grow`. A
walking call's cost is the sum of what it walks of its arguments, each
walked whole one after another.

## 7. Steps, once this note is agreed

Each step is tested before the next begins. The front end comes first,
in both parsers, because the corpus is checked by both.

1. **Parse and carry.** Accept §2's forms in the Rust parser
   (`parse.rs`, `top.rs`) and the FX-26 parser (`parser-types.fx`,
   `parser-exps.fx`, `parser-top.fx`). The AST gets a `Prediction { name,
   at_most, at_least_reserved, span }` on `subr` parameters (per
   constructor path), on recursive bindings and on walking calls. Update
   `docs/fx26-grammar.md`. Refusals: the wrong place, `#:at-least`, an
   alias. Tests in `tests/programs/predict/`, both front ends.
2. **Check `E`.** Scope the names, check `pure` and `int`, and refuse
   otherwise. Show predictions in `,help` and `--reps`. Contexts' names
   are scoped here too, if Q12 puts them in the first version: parse
   `define-cost-prediction-context`, `with-cost-prediction-context` and
   `#:reads-cost-prediction-context` in both front ends, and refuse a
   context's name outside predictions.
3. **Lint and strict.** Find the loop sites (§2.3, groups as strongly
   connected parts of the call graph) and the parameter sites, compute the
   walk summaries (§4.3) in the same pass, and wire
   `--cost-predictions`. Golden output on the five corpus programs
   before annotation, then annotate them until strict passes.
4. **Check mode on `rs-scheme-vm`.** Per-activation counters (an
   integer passed by value where the loop has only tail calls),
   thresholds, deferred comparisons, level records and the hidden
   argument that carries them into callees, the site mark and reports,
   all in `lower.rs`, plus a
   small runtime support file. The walking operations get counting twins
   that are called only in check mode. Also the erasure test, the demo,
   and goldens.
5. **Other machines.** Until one supports check mode, it refuses
   `--check-cost-predictions` and names `rs-scheme-vm` (§9, Q10).

As built (`CLAUDE_CHOICES.md` 302-305), steps 1 and 2 in the front end
written in FX-26: `parser-predict.fx` takes predictions out of a
program's forms as `predict.rs` does, before any is expanded, with its
refusals at its places; each bound is kept as a top-level form of its
own, `t-cost-bound`, put before the form it was written in and checked
there, as an `int` and pure, by the checker written in FX-26. The AST
keeps no prediction on a parameter or a binding in either front end: the
Rust one keeps them on the checker beside the trees.

Steps 1 to 4 make the demo. Step 5 is not needed for the goals.
Contexts in check mode (§4.6) are part of step 4, or a step 4b right
after the demo, as Q12 decides. Either way steps 2 and 4 are built with
room for them: the names' scoping has a third kind beside parameters'
sizes and loops, and thresholds may wait on a value read at entry.
Cost measures (§2.8) are, as recommended in Q15, a step 4c after
contexts: lazy counting stays for the standard collections, and
measures add what it cannot reach.

## 8. Not in this work

Lower bounds, which are reserved only. Static checking of predictions,
or inferring them. A cost model with units or weights (§0: cost stays
abstract). Predictions on results or on local
variables. Predictions on loops over integer ranges that walk no
collection (beyond being allowed: §9, Q7). Making a broken prediction
fail a run, beyond a flag if wanted (Q9). All of these can be built on
this design later, and none of them serves the two goals now.

## 9. Open questions

**Status, 2026-12-19, as building starts.** Q1, Q6 and Q12's name are
the user's decisions. The rest are taken as recommended below, by
default: the user said "Your current plan seems good" and then "Ready to
start?", and each choice is logged in `CLAUDE_CHOICES.md`. Any of them may
still be overridden. For Q12 that means building contexts as step 4b,
after the demo, with steps 2 and 4 shaped for them. Q13 to Q15, on cost
measures (§2.8), were added after building started and are open.

**Q1. The spelling.** Decided (the user's, 2026-12-19): `#:of-size n
#:at-most E`. It matches `#:at` and `#:show`, reads as English, keeps
room for `#:at-least`, and says that `n` is a size. Rejected: `#:as n`,
the first draft's, which read as if it named a loop's induction variable;
`#:size (n <= E)`, one keyword with the math written out, but infix inside
a Lisp; and a form, `(predict (n E) T)`, which nests every level in
another list and buries the constructor.

**Q2. A bare `string`, or another base collection type.** I recommend
allowing `(string #:at-most 80)` only with a prediction. The other choice
is to say `string` takes none and ask for `(stringof R …)`, which would
change the parameter's type.

**Q3. Aliases.** `(define-type ints (listof int @heap))` is common, and
`(l : ints)` then has nowhere to put a bound. I recommend `(ints #:at-most
1000)`: an alias applied to nothing but a prediction, allowed when it
expands to one collection constructor at the top. An inner level then
cannot be predicted through the alias. The other choice is to make the
author write the type out.

**Q4. Is a prediction part of the procedure's type for subtyping?** I
recommend no (§2.6). The price is that passing a predicted procedure
where a plain `subr` is expected loses the caller's site in reports.
Making it part of the type would refuse nothing useful and would put the
prediction in every comparison.

**Q5. A name on a loop.** What `#:of-size k` on a loop should mean is not
settled, and the spelling reads oddly there: a loop has a count, not a
size. Its final count is known only when it returns, which is after
anything nested in it has run. I recommend parsing it, scoping it, and
refusing it in check mode as "not yet" until a use shows what it should
mean. The candidates: the loop's own bound, or the count of the
innermost enclosing activation of it so far.

**Q6. How far a parameter's level is followed.** Decided (the user's,
2026-12-19: "Put Q6 into first version. I want us to be ready for the
more obvious generalizations to general recursive loops"). A level is
followed into every procedure of the program it is passed to, through
walk summaries and a hidden argument in check mode (§4.3). Calls through
a value are not followed. Whether they should be, by carrying a summary
in a procedure's type, is left for when a program needs it.

**Q7. Loops over integer ranges.** `interval-list`, `(go (+ i 1))` up to
an `int` parameter: they build or walk no collection, so §3 does not ask
for a prediction. I recommend allowing one, counted as a loop, but not
listing them as missing. Should they be listed?

**Q8. The standard environment and the prelude.** I recommend not
linting them. Their walking operations are predicted at each call (§2.3)
instead.

**Q9. A broken prediction and the run.** I recommend a report, no
failure and no change to the exit status, with
`--cost-predictions-fatal` for CI if wanted. `fixpt test` would then
treat a report as a failure of the test.

**Q10. Machines.** Check mode on `rs-scheme-vm` first (lowered Scheme,
the cheapest place to emit counters). Is that enough for now, or do you
want the fastest machine (`fast`) to support it before this is called
done?

**Q11. What `k` compares.** The brief says "by log2 bit length". I read
that as bit lengths compared as integers, which makes a band of 2^k to
2^(k+1) times the prediction depending on where `p` falls in its power
of two: 64 reports at 256 (4×), 127 also at 256 (2×). The alternative,
`log2(o) - log2(p) > k`, is the same everywhere (64 reports at 129) but
needs a floating-point or ratio comparison. I recommend the integer
reading as the brief wrote it. Is that what you meant?

**Q12. Cost prediction context** (§2.7, §4.6). The name is decided,
three things are left:

- *The name.* Decided (the user's, 2026-12-19): the whole feature is
  *cost predictions*, and the context is a *cost prediction context*:
  `define-cost-prediction-context`, `with-cost-prediction-context`,
  `#:reads-cost-prediction-context`; the flags `--cost-predictions`,
  `--check-cost-predictions`, `--cost-prediction-bits`. Not "ghost",
  which `TODO.md` §362 (deferred) uses for state the verifier *does*
  read; a context here is the opposite in that respect.
- *Explicit or dynamic.* The alternative to marks is explicit ghost
  parameters, declared by the callee and supplied at each call: every
  dependency written where it is made, but every procedure in between
  must pass it on. I recommend the dynamic context with
  `#:reads-cost-prediction-context` in the signature, which reaches through the
  procedures in between and still shows who depends on what.
- *Processes.* I recommend that a context not cross into a spawned
  process unless set again inside it. Copying it in would have to
  respect what a process may be sent (`docs/fx26.md`, "What a process
  may hold").
- *When.* The demo and the five corpus programs need none of it. I
  recommend building it as step 4b, right after the demo, with steps 2
  and 4 shaped for it from the start. Or it goes into step 4 itself.

**Q13. Where a measure is declared** (§2.8). Only inside an abstract
type's implementation, whose module alone can make and change its
values, so every constructor and mutator is in one place and the lint
can list those without a clause? Or on any datatype's constructors too,
so a plain `define-datatype` tree can have one, its constructors
updating it wherever they are called? I lean to both, with a
`define-datatype`'s measure given by a clause per constructor, since
those constructors are the only way to make its values.

**Q14. One measure per type, or several named.** Depth and node count
of the same tree are both natural. Several named measures need the
prediction to say which (`#:measured-by depth`); one per type needs
nothing more. I recommend several, named, with `#:measured-by` left out
where a type has one. Also here: whether the built-in measure of
`utf8`, `bytes` and `str` counts bytes or characters. I recommend bytes,
the length that is O(1).

**Q15. When.** Measures could replace the lazy list counting of §4.3,
since a kept length is exact at entry, or come after it. Lazy counting
is designed and asks nothing of a program's own types; measures need a
clause in every constructor and mutator of a measured type. I
recommend keeping lazy counting for the standard collections and
building measures for the program's own types as step 4c, after the
demo and contexts.
