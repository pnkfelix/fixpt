# FX-26 in a web page

The whole toolchain runs in a browser: the reader, both checkers, the
front end written in FX-26, the compiler to cellular words, and the
machines that need no machine code. A page embeds it as an element,
`<fx-repl>`, or drives a session from script. Nothing runs on a server.
The server only serves files.

```html
<script type="module" src="https://example.org/fixpt/fx-repl.js"></script>
<fx-repl>
(define sq (subr pure (int) int) (lambda (x) (* x x)))
(sq 7)
</fx-repl>
```

`web/index.html` is a demo page that runs the README's examples.

## Which of HTML, JavaScript, asm.js and WebAssembly does what

- **WebAssembly: all of the toolchain.** The Rust workspace is compiled
  for `wasm32-wasip1`, as the crate `fixpt-web`. Through WASI, std's
  clocks, environment and files work unchanged, so the front end's
  heap-image cache, `fasl::cache_dir()`, works too. The module is a
  *reactor*: it has no `main`. The page calls three exports. Nothing is
  rewritten in JavaScript, so the browser runs the same checker and
  compiler as the command line, and gives the same answers. The README's
  outputs match exactly.
- **JavaScript: the host, kept small.** It has four parts:
  - `wasi.js`: WASI preview 1 over a file system held in memory;
  - `fixpt-core.js`: loads the module, runs it, and turns its output into
    events;
  - `fixpt-worker.js`: runs a session in a Web Worker, so a long check or
    a loop never freezes the page;
  - `fixpt.js`: the page's interface, `Fixpt`.

  There is no framework, no bundler and no dependency. These are ES
  modules served as they are.
- **HTML: the custom element `<fx-repl>`.** A custom element works in any
  page and any framework, or with none. Its Shadow DOM keeps the page's
  CSS out of the REPL and the REPL's CSS out of the page. The page styles
  it through CSS custom properties and `::part`.
- **asm.js: not used.** asm.js has no 64-bit integers, and every heap word
  here is a `u64`. Each word operation would become a pair of 32-bit
  operations. That would make it slower than WebAssembly and gain no
  browsers in return: every browser has run WebAssembly since 2017, and
  the browsers asm.js would add have too little memory for the front end
  anyway. Emscripten's asm.js output is also no longer maintained.

The native machine code backends cannot run here: a module cannot write
code into its own memory and jump to it, nor catch a fault with a signal.
But it can make a new module at any time and call into it, and that is
how `fx-cells-wasmjit` compiles: its Stage B turns the cellular words a
program runs most into WebAssembly (see "Compiled code" below). It is the
default, where the browser runs WebAssembly's tail calls (Chrome 112,
Firefox 121, Safari 18.2 and later); elsewhere the default is
`fx-cells-rsinterp`, the same machine interpreted: the front end written
in FX-26, compiling to cellular words, which the cellular machine written
in Rust runs. `rs-scheme-vm` and `fx-ast-eval` also work. The module's
own default, for a host that cannot make modules, is `fx-cells-rsinterp`;
the worker chooses (`tailCalls` in `web/fixpt-worker.js`).

## The pieces

| file                        | what it is                                                     |
| --------------------------- | -------------------------------------------------------------- |
| `crates/fixpt-web`          | the module: `start(machine)`, `eval(text)`, as events          |
| `crates/fixpt-memmgmt/src/wasm/` | memory, files and the rest, where WebAssembly has no system calls |
| `crates/fixpt-runtime/src/wasm/tty.rs` | no terminal: the standard input only              |
| `web/wasi.js`               | WASI preview 1, with `MemFS`, a file system in memory         |
| `crates/fixpt-native/src/wasm.rs` | cellular words compiled to WebAssembly (`fx-cells-wasmjit`) |
| `web/fixpt-core.js`         | instantiate the module; its output as events; `jit_install`, `go` |
| `web/fixpt-worker.js`       | a session in a worker; the downloads, and IndexedDB           |
| `web/fixpt.js`              | `Fixpt`: start, `eval`, `restart`, `terminate`                |
| `web/fx-repl.js`            | `<fx-repl>`                                                   |
| `web/build.mjs`             | makes the distribution, and tests it                          |
| `web/index.html`            | the demo page                                                 |

### What a session says: events

The module writes its results to the standard output, one event per
line, each as `U+001E` followed by JSON, `{"kind": …, "text": …}`.
`fixpt-core.js` takes those lines apart. Any other output is the
program's own, and becomes an `output` event. The kinds are:

- `checked`: what checking found, as soon as it is found and before the
  form runs. For an expression it is `: type ! effect`; for a definition,
  `name : type ! effect`. This is what `fixpt eval` prints.
- `printed`: what the program printed.
- `value`: the form's value.
- `error`: an error, at `<input>:LINE:COL:`, in the CLI's words.
- `note`: something the session says, such as which machine it is on.
- `output` and `stderr`: the program's own output.

`eval` returns 0 when every form ran, 1 when one failed, and 2 when no
session was started. It returns −1 when the module trapped. A trap ends
the session, and the next `eval` starts a new one.

### From script

```js
import { Fixpt } from 'https://example.org/fixpt/fixpt.js';
const fx = await Fixpt.start({ onProgress: (p) => … });  // or { machine: 'rs-scheme-vm' }
const status = await fx.eval('(+ 1 2)', (e) => console.log(e.kind, e.text));
// checked : (nat 3) ! pure
// value 3
await fx.stop();  // ends the entry running ("Stopping a form")
fx.restart();     // a fresh session
```

Evaluations queue up: each starts when the one before it is done.
Definitions persist across them.

### `<fx-repl>`

The element's text is a program: it is shown and run first, and its
indentation is removed. The reader can then type more:
- Enter runs an entry whose brackets close.
- Shift+Enter starts a new line.
- Up and Down recall earlier entries.
- While an entry is typed, a line under it says what the checker finds
  ("Help as you type").
- Stop ends the entry running ("Stopping a form").
- Clear empties the log.

The attributes are documented at the top of `web/fx-repl.js`:
- `machine`;
- `session`: REPLs with the same name share one session and its
  definitions, as a notebook's cells do. By default every REPL on a page
  is in session `page`.
- `run`: `visible` (start when first scrolled into view, the default),
  `load` or `click`;
- `src`: a program to run first;
- `base`: where the distribution is;
- `steps`: each form's step limit, a number or `none` (20 million by
  default, about 50 ms of compiled code);
- `prompt`;
- `hints`: `off` for no help as you type.

`Fixpt.start` takes `steps` too.

It is styled with `--fx-bg`, `--fx-fg`, `--fx-muted`, `--fx-accent`,
`--fx-error`, `--fx-border`, `--fx-font` and `--fx-height`, and with the
parts `log`, `input`, `hint` and `status`. It follows the reader's dark mode.

### Help as you type

As the command-line REPL does, `<fx-repl>` says what it can about an
entry before it is entered, on a line under it:
- an error in a subform already finished, its text underlined: `(+ 1 (car
  5) ` marks the `5`;
- what the argument at the cursor must be: `(+ (sq 3) ` says "argument 2
  of + wants int";
- what goes next, from the grammar and the types around it: `(if ` says
  "`(if test then else)`";
- a finished expression's value, where its effect lets it run early (a
  budget of its own bounds it): `(+ (sq 3) 1)` says "= 10".

Both REPLs use the same code, `fixpt_fx26::typing::notes`. It closes off
what is typed as `fixpt_read::partial` says and checks it with the
checker written in Rust, all of it forgotten afterwards. The module
exports it as `fixpt_web_notes`, and `Fixpt.notes(text)` returns the
notes as `{message, error, from, to}`. A note takes 0.1 ms, or 2 ms with
a value run early on `fx-cells-wasmjit`. The element asks once the
reader has paused for 120 ms. Only the newest request waits behind an
entry running: one the reader has typed past is never sent, and
resolves to null.

The command-line REPL's tests of this (`fixpt-cli`, `fx26::speculative`)
were run through the module under Node, on `fx-cells-wasmjit` and
`rs-scheme-vm`, and gave the same notes.

### Stopping a form

Where the page is cross-origin isolated (served with
`Cross-Origin-Opener-Policy: same-origin` and
`Cross-Origin-Embedder-Policy: require-corp`), `Fixpt` shares a flag
with its worker in a `SharedArrayBuffer`. `stop()` sets it. The cellular
machines ask the module's `fixpt.interrupted` import at the end of each
time slice (`SLICE`, 65536 steps), where they already poll for signals,
so register code stops at its next entry or branch back. The entry
ends with the error `interrupted`, and the session and its definitions
are kept. In Chromium, a loop with no step limit stopped within 41–74 ms
of the click, and `(+ kept 1)` then gave 43.

- Only the program's own code is interrupted. The front end checking a
  definition, or a program word the front end runs, goes on: stopped
  midway, it left the session's environment half made, and the next
  entries failed with "unbound variable `+`". A new session serves
  instead (below).
- Entries queued behind the one stopped are not run. Each resolves to 1
  with the note "not run: stopped".
- The worker clears the flag when an entry starts.

Where that cannot be, `stop()` starts a new session and runs the entries
before the stopped one again in it, their events unseen: the user's
choice (2026-12-19) over undoing the front end's state, which spans the
checker, the reader, the macros and the Rust session. That happens:
- where the page is not isolated: there is no shared memory, and the
  worker runs `eval` without returning to read messages;
- on `rs-scheme-vm` and `fx-ast-eval`, which do not poll;
- where the entry has not ended 250 ms after Stop: the front end is
  checking or compiling it, which is not stopped midway.

`Fixpt` keeps each entry that ran, in order. One that was stopped, or
that stopped the module, is not kept, nor run again; so a definition
before the stopped form in the same entry is lost. Running the entries
again costs the time they took, and their effects happen again, unseen.
`stop()` resolves, once the session can take entries, to
`{kept, replayed}`; `restart()` alone starts a session without them.

In Chromium, with `<fx-repl steps="none">` and `(define kept 42)` first:
- a loop, on an isolated page: interrupted 80 ms after the click, the
  session as it was;
- the same loop on a page not isolated, or an entry whose definition
  the front end took 5 s to check and compile (a `let*` of 500
  bindings, before 2026-12-19; 2.6–3.8 s now), isolated or not: a new
  session in 1.1–1.3 s, the entries before run again.

Each time `(+ kept 1)` then gave 43, and the stopped definition was not
made.

### From another site

A page may load the distribution from another origin. Browsers refuse to
start a worker from a script of another origin, so `fixpt.js` starts a
module of the page's own origin, made from a `Blob`, that imports the
worker's script. The distribution's server must then send
`Access-Control-Allow-Origin` (CORS). This was tested with a page and the
distribution served from two different ports.

## Building

```
$ rustup target add wasm32-wasip1
$ CARGO_TARGET_DIR=target-wasm cargo build --release --target wasm32-wasip1 -p fixpt-web
$ node --stack-size=7000 web/build.mjs target-wasm/wasm32-wasip1/release/fixpt_web.wasm dist
```

A separate target directory keeps the native build's cache intact.
`build.mjs` does the following:

1. Starts `fx-cells-rsinterp` once. That checks the front end, compiles
   it, and saves its heap image, as the first `fixpt` on a new machine
   does.
2. Checks that a second session starts from that image.
3. Runs a smoke test: `(sq 7)` must give its type, then `49`.
4. Writes the distribution: `fixpt.wasm`, `front-end.img`,
   `manifest.json`, and the JavaScript and HTML.

Then `node --stack-size=7000 web/test.mjs dist` tests the distribution
under Node, as a page would use it: on `fx-cells-wasmjit` and
`fx-cells-rsinterp`, entries and a front-end module loaded by name; the
help as you type, on the command-line REPL's own cases; and Stop. It
takes some seconds. `.github/workflows/web.yml` runs the build and the
tests on each push that changes the crates or `web/`.

Node needs `--stack-size`, because its default stack is too small for the
checker's recursion. Browsers' workers have stacks that are large
enough. The module's own stack is 64 MB, set in `.cargo/config.toml`.

Serve the directory with any static server. `build.mjs` writes each
large file with a gzip copy (`.gz`) and a Brotli copy (`.br`), and strips
the module's custom sections (Rust's function names, 1.4 MB, are only for
a debugger's stack traces):

| file                    | size    | gzip   | Brotli |
| ----------------------- | ------- | ------ | ------ |
| `fixpt.wasm`            | 9.4 MB  | 2.8 MB | 1.9 MB |
| `front-end.img`         | 42.8 MB | 4.0 MB | 2.1 MB |
| `front-end-sources.txt` | 5.0 MB  | 1.1 MB | 0.8 MB |

A page downloads the first two. The module does not carry most of the
front end's sources, the 206 module files it loads by name (the feature
`sources-outside` of `fixpt-fx26`, which only the web's build turns on).
A session started from the image reads none of them. They are in
`front-end-sources.txt`, which the worker fetches only where it wants
one:
- to make the image, where the page could not download it;
- where a program loads a module of the front end's by name, as
  `(load-module "fx26:convention.fx")`. The module cannot wait for a
  download in the middle of a form, so the worker fetches the file with
  a synchronous request, which a worker may make. `MemFS` asks for it
  the first time the module opens a file under `/fixpt/sources`. That
  request cannot decompress the `.gz` copy, so it is 5.0 MB where the
  server does not compress the file itself. Tested on the 19 programs
  of the tests that load such modules, and in Chromium.

Leaving them out took the module from 3.6 MB gzipped to 2.8 (2.4 to 1.9
with Brotli). Two other ways were measured and not taken:
- Binaryen's `wasm-opt -Oz` made the module 13.9 MB → 12.1, but 3.77 MB
  → 3.69 gzipped, and no smaller with Brotli; it took three minutes.
- `fixpt-native`'s code generators, which the web cannot run, are
  0.09 MB of the module gzipped. Most of the code is the checker and
  compiler written in Rust (`fixpt_fx26`, 1.5 MB gzipped), which the
  REPL's help as you type and `rs-scheme-vm` use.

### Serving it

The worker asks for each large file with a HEAD request first:
- If the server compresses the file (a `Content-Encoding` header), the
  worker fetches the file, and the module compiles as it arrives.
- Otherwise it fetches the `.gz` copy and decompresses it with
  `DecompressionStream`. A server that compresses nothing therefore
  sends 6.8 MB rather than 52. A server that marks `.gz` files
  `Content-Encoding: gzip` is handled too: the browser has already
  decompressed them.

Browsers cannot decompress Brotli in a page (Chromium's
`DecompressionStream` has gzip only), so the Brotli copies, 4.0 MB in
all, reach a page only where the server sends them in place of the file:
- nginx: `brotli_static on;` (from the `ngx_brotli` module);
- Caddy: `file_server { precompressed br gzip }`.

The module should be sent as `application/wasm`, so that it compiles as
it arrives. Another type still works, but the module is compiled only
once it has all arrived.

All three cases were tested in Chromium (a server that compresses
nothing, one that sends the `.br` copies, and one that marks `.gz`
files): each started a REPL and gave `(* 6 7)`.

A second visit takes the image from IndexedDB, where the first visit
keeps it. Its path names its sources' hash, so a kept image is current,
and keeping one clears any other.

The image is a cache. If a page cannot download it, the worker makes it
itself (36 seconds), and keeps it in IndexedDB too. It
does the same when the server has no image. `rs-scheme-vm` loads no
front end, so it downloads only the module.

### Measured

These were measured in headless Chromium, on a container's CPU:

| what                                              | time    |
| ------------------------------------------------- | ------- |
| `rs-scheme-vm` ready, module already compiled     | 274 ms  |
| `fx-cells-rsinterp` ready, from the image         | 867 ms  |
| making the image (Node; also the fallback)        | 36.6 s  |
| a second start from the image (Node)              | 0.42 s  |

The first start of the default machine uses about 2.8 GB of memory while
it makes the image. A start from the image uses much less.

## WebAssembly's memory: the heap on 32 bits

A wasm32 module has one linear memory of at most 4 GB, no virtual memory
and no `mmap`. The heap's 64-bit layout reserves tens of gigabytes of
address space. On a 32-bit target, `fixpt-heap` uses the same areas but
smaller (`heap.rs`, under `target_pointer_width = "32"`): semispaces of
2M words, growing to 32M; a code area of 8M words; generation chunks of
2M words. That is about 820 MB per heap. Checking the front end keeps
three heaps alive at once, so a session's peak is about 2.5 GB. When the
collector's budget would need more than fits, it gives way and collects
more often (`budget_from`), instead of failing with "the heap is full".

`fixpt-memmgmt`'s modules that need system calls have twins in `wasm/`.
Each twin keeps the same interface:
- `pages.rs` grows the memory and keeps a list of ranges given back;
- `words.rs` places a heap's words on those pages;
- `reserve.rs`: there are no reservations;
- `mapped.rs` reads a file into memory instead of mapping it;
- `exec.rs`: there are no executable views;
- `bus.rs`: no file is watched.

Memory, once grown, is never returned to the browser. That is a limit of
WebAssembly. Throwing the whole worker away (`restart`) is what returns
the memory.

Pointers above 2 GB reach JavaScript as negative `i32`s. `wasi.js`
converts each one with `>>> 0`.

## What it cannot do there

- **No threads.** `fixpt` runs on the main thread of the module, and the
  page's main thread stays free because the module is in a worker.
- **No waiting.** `poll_oneoff` answers at once. A sleep returns
  immediately, and reading the standard input finds it empty.
- **No sockets and no processes.** These fail as `Unsupported`, which
  FX-26 programs see as an ordinary failure.
- **Interrupting a form needs cross-origin isolation.** Without it,
  Stop starts a fresh session and the definitions are lost ("Stopping a
  form").
- **Files** live in the worker's `MemFS`. They do not survive a reload,
  except the front-end image, which is kept in IndexedDB.
- **One deviation from the workspace's rule on `unsafe`.**
  `crates/fixpt-web/src/exports.rs` says `#![allow(unsafe_code)]`. It
  does so only for `#[unsafe(no_mangle)]` on its three exports, which is
  how a cdylib names an export. It has no `unsafe` block.

## Editors in a page: the primitives (design, 2026-12-20)

Not built yet; `TODO.md` §365. The aim is primitives enough to build any
editing experience in a page on: a snippet of code to change and run in
a blog post, a notebook whose cells build on each other, or a whole
editor written in FX-26, Heist's say. Which of those to build is for
whoever builds it; the primitives are the same. `<fx-snippet>`, an
editable block of code that runs in place, would be the first built on
them, as the test that they are enough.

There are four groups. Each says what exists, and what would be new.

### 1. Sessions as values

Today a module instance holds one session (`WEB` in `fixpt-web`), and a
page has one per worker. Wanted: to make several, to say whether they
share definitions or not, to give each a time limit, to stop one, and to
drop one. A notebook is sessions in order, each starting from the one
before; an editor's buffers are a session each; snippets on a page
are either.

Two ways, and both are wanted:
- **A worker each**, for sessions that must be isolated. This works
  now: a page can start several `Fixpt`s. Each costs its heap (the
  front end's image is 43 MB) and half a second to start from the image.
- **Environments as values in one session**, for sessions that share:
  the global definitions so far, kept and started from again. The FX-26
  checker can take its definitions and put them back already
  (`k-defs-snapshot`, `k-defs-restore!`, which undo a form that fails);
  the Rust checker and the run time's globals would need the same. What a snapshot holds, and what it costs, is the first
  thing to find out.

### 2. Language services, by text and place

For a text and a place in it: its notes (errors, what the argument at
the place must be, a value where it may run early), the type at the
place, what could be completed there, where a name there is defined, and
the form there run.

What exists: the notes (`fixpt_fx26::typing`, `fixpt_web_notes`, 0.1–2
ms an entry); `type-at`; the query engine (`fixpt_fx26::query`), whose
`around CONTEXT` gives the local names in scope at a place, the start
of completion. Each is in Rust, over the Rust checker.

What would be new:
- **Edits, not texts.** A service is told a change (where, what was
  there, what is now) and keeps the text. Places are characters from
  the start, as notes give them now (`char_span`), and a service says
  how its earlier places moved.
- **Checking from the first form changed.** A file is checked form by
  form, in order, so an edit to one form needs that form and the ones
  after it checked again, not the forms before. That matters for a
  large buffer: Heist's editor, 360 KB in 15 files, takes 1.2 s to
  check whole (`fixpt query`), too slow for each key.
- **The same services from FX-26.** An editor written in FX-26 should
  call them as procedures, not through the page: a built-in module over
  primitives that reach the Rust services, as `type-at` is reached.

### 3. The page, from FX-26: messages

The module runs in a worker, which cannot touch the page: a script there
has no DOM. So whatever an FX-26 program shows, it shows by sending a
message to the page's thread, and whatever the page sees (a key, a
click, a timer, a paste) comes back as a message. That is the shape of
FX-26's processes already: mailboxes, and messages copied, of the types
that may be sent (`docs/fx26.md`, "Processes and `par`", "What a
process may hold: transmissible types").

So the page is a process. A program sends it messages, and receives
the page's events in its mailbox, with `receive` and `pselect` as for
any other process's. What the messages say is the protocol below,
drafted from how applications in a page, and code editors there, are
built. It is a draft, to be tried by building on it.

#### What a worker cannot do, which shapes it

- **It cannot wait for an answer from the page.** A message to the page
  is answered, if at all, by a later message. So nothing the program
  draws may need an answer before it goes on: it names what it makes.
- **It cannot decide during an event.** A browser asks, while it
  dispatches a key or a paste, whether its own action is to be
  prevented (`preventDefault`), and that answer must come before the
  handler returns, on the page's thread. The worker has not seen the
  event yet. So which events are prevented is said beforehand, when the
  program listens.
- **It cannot measure.** Where a line wraps, how wide a character is,
  how tall a node is: only the page's layout knows. Sizes come to the
  program as events (a surface's rows and columns, after a resize), or
  as the answer to a question it asked.
- **Some actions need the user's gesture, at once.** Writing to the
  clipboard, and going full screen, are allowed only during the event
  that a person made. An answer from the worker comes too late. So the
  page acts from what the program told it beforehand (the text that a
  copy takes, below).

#### The program draws by naming what it makes

The page holds a tree of nodes for the program, under one root that the
page gives it: the element of `<fx-snippet>`, or of an application's
element, in a shadow root, so that its styles stay its own. The program
changes the tree by messages, each naming nodes by numbers the program
chose, so that no message waits for an answer:

| message | does |
|---|---|
| `(make id tag)` | an element, not yet in the tree |
| `(text id string)` | a text node |
| `(set id attribute value)`, `(unset id attribute)` | an attribute |
| `(style id property value)` | one CSS property |
| `(class id name on?)` | a class added or taken off |
| `(put id parent before)` | into `parent`, before node `before` (or at the end) |
| `(drop id)` | out of the tree, and forgotten, with what is in it |
| `(sheet css)` | a style sheet, for the root's shadow |
| `(focus id)`, `(scroll id x y)` | as their names say |

The page applies them in order, and a batch at once: the program sends a
batch, and the page applies it at its next frame
(`requestAnimationFrame`), so that a key that changes fifty nodes draws
once. Not offered, for safety: `innerHTML`, `<script>`, attributes
`on…`, and URLs other than `https:`, `data:` images and the page's own.
The page refuses what is not allowed, and says so as an event.

The DOM is the way for most things. For an editor of the Emacs lineage,
which thinks in rows and columns, two surfaces of the page's own are
cheaper than a node for each character:
- **A grid**: `(grid id rows cols)`, then `(cells id row col string
  face)` to write a run of cells, and `(faces id …)` to name the styles
  that a face is. The page draws it with a span for each run of a face,
  or on a canvas, and tells the program its rows and columns when it is
  resized.
- **A text input**: `(input id)`, a hidden `textarea` that holds the
  keyboard's focus, as the editors in pages do. Typing, input methods
  (composition, for languages typed in several keys), dictation and the
  screen reader's view of the text all go through it; the program draws
  the text itself, and is told what was typed.

#### The page tells the program what happened

A program listens: `(listen id kind prevent)`, for events of `kind` on
node `id`. `prevent` says beforehand which of them the page prevents:
none, all, or, for keys, those that match a list (so that the program's
`C-x` is the program's, while the browser keeps its own keys; it never
gets `C-w` or `C-t`, which close and open tabs, whatever the page says).

What comes back is data, never a node or a function of the page:

| event | holds |
|---|---|
| `key-down`, `key-up` | node; `key` and `code`; shift, control, alt, meta; repeated? |
| `typed` | node; the text the input took, and where (`beforeinput`'s kind) |
| `composing` | node; the text so far of a composition, ended? |
| `pointer` | node; down, up or moved; x and y in the node; buttons; modifiers |
| `wheel` | node; dx and dy |
| `resized` | node; width and height; a grid's rows and columns |
| `focus` | node; got or lost |
| `paste` | node; the text pasted |
| `answer` | the number of a question; its answer |
| `refused` | a message the page would not apply, and why |

Events that come fast are joined while the program is busy: of moves of
the pointer, of wheel turns and of resizes, the page keeps the last (or
the sum) until the program has taken the ones before, which it says by
an acknowledgement. Keys, typing and pastes are never joined or dropped.

#### Questions, the clipboard, timers and storage

- **Questions**: `(ask n what)`, where `what` is a node's box, a text's
  width in a node's font, or the selection; the answer comes as
  `(answer n …)`.
- **The clipboard**: `(copy-text string)` tells the page what a copy
  would take now, kept up to date as the program's selection changes,
  so that the page's `copy` handler gives it at once, in the person's
  gesture. Pasting needs nothing: the page sends `paste`. Writing to the
  clipboard otherwise (`navigator.clipboard`) is the page's to refuse.
- **Timers** need no page: the worker has its own. The scheduler's
  timers (`pselect`'s deadlines) become a `setTimeout` in the worker,
  whose firing is an entry into the module, as an event is.
- **Storage** needs no page either: a worker has IndexedDB, as the
  front end's image already uses. Its answers are entries too.

#### In FX-26, and through the module

In FX-26 this is a built-in module (`fx26:page.fx`, say) of two sum
types, the messages and the events, both of types that may be sent,
and of the process that is the page: sending to it, and an inbox it
sends events to. Across the module's edge, a batch is encoded as JSON,
as notes are now, until it is measured to matter; then in a binary form.
The page's side is a small script beside `fixpt.js`, which keeps the
numbered nodes, applies batches, and listens.

### 4. Waiting for the page

An editor is a loop that waits for the next event. On the web it may not
block: a worker that blocks receives no messages. (The one way to
block, `Atomics.wait`, needs a cross-origin isolated page, the split
Stop has.)

What the scheduler does already makes this possible without stopping
the machines in the middle of a run (`fx26:processes.fx`,
`fixpt_runtime::sched`):
- **A task that waits is captured.** It takes the rest of itself up to
  its prompt, leaves a waker with what it waits for, and aborts. Waiting
  for the standard input works so: its wakers are kept
  (`STDIN_WAITERS`) and run when input comes.
- **The first task is not.** The program's own form, waiting, runs the
  others and then blocks in the runtime (`main-wait`, `timers_wait`).

So a program that waits for the page runs as a task it spawns: the
form that spawns it ends, the entry returns, and the task waits,
captured, in the session. An event is then an entry of its own into the
module: its message put in the task's mailbox, its wakers on the run
queue, and the tasks that can run run (`drain`) until none can, when
the entry returns. Nothing in the machines changes. What would be new:
- the export that delivers an event, and the page's events as a
  process's;
- a form that waits for the page in the first task refused, or made a
  task, rather than blocking for ever;
- **an entry that returns before it is done.** A task that computes for
  long would keep the page's events waiting. The scheduler preempts at
  the end of a time slice already (`preempt_due`); an entry could return
  there too, saying that there is more to run, and the page enter again
  after its own messages. Stop's poll is at the same place.

### What to settle first

1. The protocol of group 3: drafted above, to try by building a small
   editor on it.
2. What an environment as a value holds, and costs (group 1).
3. Edits and places (group 2): one form for both the JavaScript API and
   FX-26's.

Then, in order of what each unblocks: delivering events and returning
before done (group 4), which a program needs to run at all; the
services by edit and from FX-26 (group 2); the page as a process (group
3); `<fx-snippet>`; environments as values (group 1).

## Compiled code: `fx-cells-wasmjit`

`fixpt_native::wasm` compiles cellular words to WebAssembly while they
run. A word becomes one module of one function, which the page's
JavaScript compiles and puts in the main module's function table
(`jit_install` in `web/fixpt-core.js`). The cellular machine calls it
through that table, with no JavaScript in between.

**What the code does.** The machine asks the compiler, through the hook
`fixpt_engine::cellular::CellJit`, whenever it enters a word, returns to
one, takes a branch back, or has just run a cell that compiled code
stopped at. Code runs the word's cells from there, on the machine's own
stacks, and returns before the first cell it does not run. It runs:
- the stack's routines, `lit`, `slot`, `slot!`, `free` and `global`;
- the fixnum arithmetic and comparisons, `int-` and plain;
- `car`, `cdr`, `eq`, and `field` of a bloblet with a trailer;
- `branch` and `0branch`, within the word;
- `call`, `tailcall`, `tcall` and `ttailcall` of a cellular closure, and a
  word's cell, which enters that word;
- `return` and `exit`, to a word above the run's base;
- `cons`, and `closure` of up to 16 free values, where the heap has room;
- `rcons` (`prim` of `%region-cons`), where the region's chunk has room;
- `field@` and `field!`, a field by number, and the runtime's primitives
  the front end calls most (below).

Everything else stops it: other allocation, control, runtime primitives, a
call of anything but a cellular closure (an adapter, a native closure, a
continuation), a return through a prompt or a mark. So does each of
those cells' slow way: a bignum, an overflow, a value of the wrong type,
a field it cannot check. A cell it stops at has not run, so the machine
runs it as it always would, and traps as it would. The machine stays the
oracle. Fuel is spent cell by cell as the machine spends it, and the
stacks' limits are checked at a call and a taken branch, as the machine
checks them.

**Allocation.** Code allocates as the native machines' code does
(`Heap::top_address`). It takes the words from the heap's top, short of
a limit (`Heap::inline_limit_strict`), and writes the object there: a
pair, or a closure laid out as `make_bloblet` lays one out. The limit is
where the machine's next safepoint would collect, so a collection comes
where it always would, whichever machine runs the program. It is 0
whenever a collection is due already: a major one, the code area's, or
under the stress policy (`gc_every`). Past it, the code stops before the
cell, and the machine runs it, collecting first. No collection happens
while code runs, so the code needs no safepoint of its own.

An `rcons` takes its two words from the region's current chunk, through
the heap's table of chunks (`Heap::region_table_address`), as the
native machines' register code does. Anything else is the machine's: a
handle that is no region's, a region with no chunk, a full chunk. The
machine's `prim` is a safepoint, so the code stops there too where that
would collect.

**Primitives.** The front end, which checks and compiles each form,
runs most of the cells of a short program. The cells its compiled code
stopped at most were calls of a few runtime primitives
(`FIXPT_WASM_JIT_STATS` counts them). The code now runs these itself, in
their common case: `char-whitespace?` of an ASCII character,
`%fx26-char-in?`, `string-length`, `string-ref`, `symbol?`,
`%symbol-hash`, `%bloblet-fields`, `%bloblet-set!` and
`%fx26-bitwise-and` of fixnums. Each checks what the primitive checks,
the object's kind from its header, and stops otherwise, so the machine
reports the error. Each stops too where the machine's `prim`, a
safepoint, would collect.

A store into a field (`field!`, `%bloblet-set!`) makes the write
barrier's test in line, as the native machines' code does: storing
what is not a reference, or storing into the nursery, needs nothing
more. The place's generation comes from the heap's table
(`Heap::gen_table_address`). Any other store is left to the machine.

**Calls and returns.** A call or a return the code runs does the
machine's work: it pushes or pops the return entry of four values, moves
the frame, and slides a tail call's values down. Then the code goes on
in the code of the word it went to, by a tail call, so WebAssembly's own
stack does not grow, however deep the program recurses. The tail call is
through `go(frame, f)`, a function of a module of one instruction that
`fixpt-core.js` makes, `return_call_indirect` of the table's function
`f`. Each module imports `go` rather than the table, because V8 makes
each change to a table cost more for each instance that imported it,
live or not. Each install cost more as installs went on: 1.8 s per
10,000 at first, and 16 s per 10,000 at 40,000. Through `go`, it stays
near 40 ms. It finds that code by the word's address, in a table of 4096
entries the compiler keeps in memory, the *links*: each entry a word and
its function. A word not there stops the code, at the word's cell it
went to. The machine then asks the compiler for that word's code, which
puts the word in the links, and runs it. The links are emptied when the
heap's `move_count` changes and when code is let go. The machine gives
the code room on both stacks, 16 values at first, doubled when code used
most of it and halved when code used little, up to 4096.

**The code holds no address.** An operand that is a reference, such as a
`lit` of an object or a global's cell, is read from the word as the code
runs, as the native machines read it. So a collection may move a word
and its code still works. The code depends only on the word's *shape*:
its routines and its operands that are not references. Code is kept by
shape, and words of the same shape share it. A word's shape is found by
its address until the heap's `move_count` changes, first through a
direct-mapped array, then a map.

**When.** A word is compiled the 1000th time it is entered or loops
(`FIXPT_WASM_JIT_AFTER`). Fewer compiles hundreds of the front end's
words that each run only a few times, costing more than they save. The
code is entered only where it would run at least four cells, or reach a
branch, a call or a return, before stopping. Entering costs about what interpreting a few
cells does. Words of more than 4096 cells are not compiled.

**Letting code go.** Code that is not used is let go, and its slot in
the function table is used again. The compiler sweeps every 16 changes
of `move_count`, or after 4096 new shapes. A sweep lets go the code of
every shape that was not looked up since the sweep before the last. The
compiled code kept is also held under a number of bytes
(`FIXPT_WASM_JIT_BYTES`, 16 MB by default). Past it, the least recently
used code goes first. A shape let go is compiled again if it gets hot
again. JavaScript's `jit_uninstall` empties the table's slot, so the
engine can collect the module.

`FIXPT_WASM_JIT_TRACE` prints each word as it is compiled, and
`FIXPT_WASM_JIT_STATS` (or `=N`, for the N most) prints, after each `eval`, the words compiled,
their bytes, the bytes kept, the code let go and in how many sweeps,
the calls into their code, and the cells those calls ran.

### Measured

These are the benchmarks of `crates/fixpt-fx26/tests/programs/bench`,
best of 3 under Node, each an `eval` (its checking and compiling by the
front end included), with no step limit (`FIXPT_STEP_LIMIT=none`):

| program           | `fx-cells-rsinterp` | `fx-cells-wasmjit` | ratio  | no prims | no `rcons` | no allocation | no calls |
| ----------------- | ------------------- | ------------------ | ------ | -------- | ---------- | ------------- | -------- |
| `captures.fx`     | 141 ms              | 126 ms             | 1.12×  | 0.92×    | 1.22×      | 1.25×         | 1.16×    |
| `closures.fx`     | 1162 ms             | 375 ms             | 3.10×  | 2.99×    | 3.26×      | 2.16×         | 1.34×    |
| `fib.fx`          | 363 ms              | 99 ms              | 3.67×  | 3.84×    | 3.71×      | 3.84×         | 1.25×    |
| `helpers.fx`      | 1734 ms             | 577 ms             | 3.01×  | 3.15×    | 3.12×      | 3.06×         | 0.97×    |
| `lists-region.fx` | 1381 ms             | 154 ms             | 8.98×  | 5.93×    | 2.37×      | 2.21×         | 2.82×    |
| `lists.fx`        | 894 ms              | 192 ms             | 4.65×  | 4.06×    | 4.71×      | 2.29×         | 1.53×    |
| `loop.fx`         | 1377 ms             | 100 ms             | 13.8×  | 11.7×    | 12.0×      | 10.7×         | 12.3×    |
| `tak.fx`          | 207 ms              | 83 ms              | 2.49×  | 2.15×    | 2.95×      | 2.91×         | 1.48×    |

These are of the cellular words' stack code, before register code ran
on the web; with it, below ("Register code"), `fx-cells-wasmjit` is
faster still. Each gave the same events on both machines. The last
four columns are the ratios at the earlier steps: without the primitives in code, without
`rcons` compiled, without allocation, and without calls and returns.
The primitives cut the compiled times of the programs that allocate,
whose front-end work is a larger share (`lists.fx` from 253 ms to
192 ms, `captures.fx` from 152 ms to 126 ms); the others moved within
the noise. Most of the ratios' movement is the interpreter's. Compiling calls helped the
programs of small procedures most: `helpers.fx` averages three cells
between a call and a return. Compiling allocation helped the programs
that allocate, and `rcons`, `lists-region.fx`. A loop inside one word
gains the most: it runs entirely in compiled code.

The ratios of the short programs move by a third from run to run, mostly
with the interpreter's times. Run again, best of 5, `captures.fx` took
139 ms against 101 ms (1.37×) and `tak.fx` 273 ms against 60 ms. The
compiled code's own times move less.

The same comparison runs over the test corpora with every word compiled
at its first entry (`FIXPT_WASM_JIT_AFTER=1`), so that compiled code
runs nearly everything. Each program gets a fresh session on each
machine. All 403 programs of fourteen corpora, with the primitives in code, (`run`, `regions`,
`bloblet`, `control`, `places`, `tuples`, `unions`, `recursive`,
`listof`, `globals`, `bench`, `allof`, `anyof`, `generative`) gave the
same events on both.

In a REPL the difference is small, either way. The first form after a
start, which loads the front end's code, took about 615 ms on both. A
small form after it took 8 to 10 ms against 6 to 8 ms: the lookups at
each call and return cost a little where nothing is hot enough to
compile. Starting from the image took 0.45 s on both.

### Register code

The front end's own words come with register code, the code the native
machines run (PLAN.md 13h′): the session compiles the front end with it
(`Fx26Session::as_register_code`), and its cached image keeps it. A
program's words get it too on `fx-cells-wasmjit`, which runs it
(`Fx26Session::register_code`). `FIXPT_REGISTER_CODE=0` turns that off,
and `FIXPT_REGISTER_CODE=1` turns it on for the other machines, which
only pay for it.

`fx-cells-wasmjit` compiles register code to WebAssembly
(`fixpt-native/src/wasm/regcode.rs`, after the arm64 backend,
`cellular/regcode.rs`). `RESULT` and `REG1` to `REG8` are locals; `REG0`
is the closure. A cellular word whose twin is register code is entered
by that code, which moves its arguments from the frame into registers.
Calls and returns keep the cellular machine's protocol, a frame of
arguments and a return entry, so register code and stack code call each
other either way, and a continuation or the collector sees only what it
sees of stack code. A call of register code from register code goes on
in the callee's code, as the cellular code's calls do. A procedure that
calls itself (`invokeself`) stays in its own WebAssembly function both
ways: the call branches to its start, and a return whose entry is this
same code branches to the resume point, not out through the dispatch.
Only such code gets that branch back: in a loop that never returns it
cost V8 about a fifth.

What register code leaves to the machine is a call-out: a routine (a
`prim` that may collect, a `lambda`, a `cellular` routine, a call of
anything but a cellular closure, a return through a prompt or a mark),
a primitive that never collects, or a store the write barrier must see.
The registers still live are pushed first, under the operands
(`liveness`, as arm64 finds them). The machine runs the call-out as a
cell would, then the code goes on at a point of its own, the registers
popped (`JIT_CALLOUT` in `fixpt_engine::cellular`). So nothing is in a
register when the heap could collect, and the machine needs no map of
the registers. A time slice's end at a poll (a loop's branch back, an
entry) and a data stack short of room are the same. `cons`, `field@`,
closures and the primitives the cellular code runs in line are in line
here too, with the call-out as their slow way; so are `%make-frozen`,
`string=?`, `char-numeric?`, `pair?`, `modulo` and `%fx26-mul`, the
call-outs the front end made most after those.

Best of three `eval`s on `fx-cells-wasmjit`, in ms, with the cellular
words' stack code compiled (`FIXPT_WASM_JIT_NO_REGISTER`) and with
their register code:

| program           | stack code | register code |
| ----------------- | ---------- | ------------- |
| `captures.fx`     | 157        | 117           |
| `closures.fx`     | 357        | 197           |
| `fib.fx`          | 105        | 43            |
| `helpers.fx`      | 559        | 81            |
| `lists-region.fx` | 119        | 93            |
| `lists.fx`        | 203        | 130           |
| `loop.fx`         | 106        | 78            |
| `tak.fx`          | 54         | 37            |

`captures.fx` is mostly the machine's control (`callcomp`, `prompt`,
`abort`), which neither compiles. Measured on `fx-cells-rsinterp`, with
each cell counted by whether its word has register code, it is what
register code can cover:

| program           | cells, millions | with register code, off | on     |
| ----------------- | --------------- | ----------------------- | ------ |
| `(define x 1)`    | 12.3            | 100%                    | 100%   |
| `captures.fx`     | 21.3            | 73.4%                   | 99.1%  |
| `closures.fx`     | 110             | 15.5%                   | 100.0% |
| `fib.fx`          | 42.6            | 30.4%                   | 100.0% |
| `helpers.fx`      | 149             | 9.5%                    | 100.0% |
| `lists-region.fx` | 96.1            | 15.6%                   | 100.0% |
| `lists.fx`        | 87.0            | 17.1%                   | 100.0% |
| `loop.fx`         | 143             | 9.2%                    | 100.0% |
| `tak.fx`          | 25.6            | 53.1%                   | 100.0% |

Making it costs the front end little: 0.1% to 0.9% more cells.
All 404 programs of the fourteen corpora gave the same events on
`fx-cells-rsinterp` and on `fx-cells-wasmjit` with register code, every
word compiled at its first entry, and the benchmarks the same with a
nursery of 1024 words, where call-outs meet collections all the time.

### As a REPL

The benchmarks run one program each. A REPL is many small ones in one
session, where code is still being compiled as the front end's words
grow hot. Eighty programs of `tests/programs/run`, one after another in
one session, under Node:

| machine             | all    | median | 90th percentile |
| ------------------- | ------ | ------ | --------------- |
| `fx-cells-rsinterp` | 10.2 s | 54 ms  | 327 ms          |
| `fx-cells-wasmjit`  | 6.9 s  | 37 ms  | 204 ms          |

The smallest forms (`(+ 1 2)`, `(define x 1)`, a call), thirty of them,
take about 1 ms more each: a median of 3.1 ms against 2.1. So
`fx-cells-wasmjit` is the default.

### Next

- **More of the runtime's primitives.** The code stops most now at
  `withmark-tail`, `symbol->string`, `substring`, `reverse`,
  `string->symbol` and `string->list`, all the front end's. Taking them
  out of the profile barely moved the times: a call-out costs about what
  the primitive does.
- **Calls between procedures.** A call to another procedure and its
  return cost about 30 ns, a call to itself 11. Most of the difference is
  V8's: a tail call through `go` into another instance costs 6.4 ns, one
  within an instance 0.6 (measured alone, ten million hops). Each word is
  a module of its own, so each call and each return is such a hop. Passing
  the state and the arguments as parameters, arm64's way, did not help: a
  function taking all 25 locals ran no faster across words and 15%
  slower within one, as V8 passes only about six in registers. What would
  help is fewer instances: words compiled together, one module for those
  that call each other. A closure's callee is not known when it is
  compiled, so that is for calls of globals.

  Measured before building it (2026-12-19), and not worth building.
  Words already name the file they come from (`name@FILE:OFFSET`), and
  the FX-26 modules are files, so a module's words could be compiled
  together, as the user suggested, without inferring who calls whom.
  But a REPL session of 66 test programs switched between words 21.6
  million times (`FIXPT_PROFILE_SWITCHES`, below), 55% of them within
  one file. At the 6–9.5 ns a switch costs, those are 70–115 ms of the
  session's 4.1–4.3 s on `fx-cells-wasmjit`: under 3%, and less, as many
  of those words are never compiled. All of them would be under 5%.

  `FIXPT_PROFILE=1 FIXPT_PROFILE_SWITCHES=FILE` writes, after each run,
  the switches between words of every run so far, a line each: count,
  from, to (`fixpt_engine::cellular::Profile::switches`).
- **Continuations stay on the machine.** WebAssembly cannot read its own
  stack. Because the code keeps the machine's stacks, the machine can
  capture them, as it does now.
