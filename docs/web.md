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

The machine code backends cannot run here. WebAssembly can neither write
code into its own memory and run it, nor catch a fault with a signal. On
wasm the default machine is `fx-cells-rsinterp`. That is the front end
written in FX-26, compiled to cellular words and run by the cellular
machine written in Rust. `rs-scheme-vm` and `fx-ast-eval` also work. The
next step is a code generator that emits WebAssembly (see the end of this
document).

## The pieces

| file                        | what it is                                                     |
| --------------------------- | -------------------------------------------------------------- |
| `crates/fixpt-web`          | the module: `start(machine)`, `eval(text)`, as events          |
| `crates/fixpt-memmgmt/src/wasm/` | memory, files and the rest, where WebAssembly has no system calls |
| `crates/fixpt-runtime/src/wasm/tty.rs` | no terminal: the standard input only              |
| `web/wasi.js`               | WASI preview 1, with `MemFS`, a file system in memory         |
| `web/fixpt-core.js`         | instantiate the module; its output as events                  |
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
const fx = await Fixpt.start({ machine: 'fx-cells-rsinterp', onProgress: (p) => … });
const status = await fx.eval('(+ 1 2)', (e) => console.log(e.kind, e.text));
// checked : (nat 3) ! pure
// value 3
fx.restart();     // a fresh session: how a page stops a run
```

Evaluations queue up: each starts when the one before it is done.
Definitions persist across them.

### `<fx-repl>`

The element's text is a program: it is shown and run first, and its
indentation is removed. The reader can then type more:
- Enter runs an entry whose brackets close.
- Shift+Enter starts a new line.
- Up and Down recall earlier entries.
- Stop restarts the session.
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
- `prompt`.

It is styled with `--fx-bg`, `--fx-fg`, `--fx-muted`, `--fx-accent`,
`--fx-error`, `--fx-border`, `--fx-font` and `--fx-height`, and with the
parts `log`, `input` and `status`. It follows the reader's dark mode.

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

Node needs `--stack-size`, because its default stack is too small for the
checker's recursion. Browsers' workers have stacks that are large
enough. The module's own stack is 64 MB, set in `.cargo/config.toml`.

Serve the directory with any static server that compresses its files:

| file              | size    | gzip   |
| ----------------- | ------- | ------ |
| `fixpt.wasm`      | 14.3 MB | 3.7 MB |
| `front-end.img`   | 42.8 MB | 4.3 MB |

The image is a cache. If a page cannot download it, the worker makes it
itself (36 seconds), and keeps it in IndexedDB for the next visit. It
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
WebAssembly. A Stop throws the whole worker away, and that is what
returns the memory.

Pointers above 2 GB reach JavaScript as negative `i32`s. `wasi.js`
converts each one with `>>> 0`.

## What it cannot do there

- **No threads.** `fixpt` runs on the main thread of the module, and the
  page's main thread stays free because the module is in a worker.
- **No waiting.** `poll_oneoff` answers at once. A sleep returns
  immediately, and reading the standard input finds it empty.
- **No sockets and no processes.** These fail as `Unsupported`, which
  FX-26 programs see as an ordinary failure.
- **No interrupting a running form.** The worker is synchronous inside
  `eval`. Stop terminates it and starts a fresh session, so its
  definitions are lost.
- **Files** live in the worker's `MemFS`. They do not survive a reload,
  except the front-end image, which is kept in IndexedDB.
- **One deviation from the workspace's rule on `unsafe`.**
  `crates/fixpt-web/src/exports.rs` says `#![allow(unsafe_code)]`. It
  does so only for `#[unsafe(no_mangle)]` on its three exports, which is
  how a cdylib names an export. It has no `unsafe` block.

## Next: a code generator that emits WebAssembly

The machines' speed on other targets comes from Stage B, which turns
words or register code into arm64 or x86_64 (`docs/repository.md`). A
third Stage B would turn register code into a WebAssembly module, and
instantiate it at run time with `WebAssembly.Module`. A module made this
way can import the session's memory and the cellular machine's entry
points, so its words could call, and be called by, the interpreted ones.
JavaScript would need one import for it, `instantiate(bytes)`, made
synchronous with `new WebAssembly.Module` inside the worker.

Register code maps well onto WebAssembly:
- registers become locals;
- the tail calls of the native convention become `return_call`, which
  every current browser has.

What does not map well is capturing a continuation: WebAssembly cannot
read its own stack. Words that capture one would stay on the cellular
machine, as they would with stack switching (JSPI) until that is
everywhere. `TODO.md` §364 records this.
