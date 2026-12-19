// The fixpt module, instantiated and driven: shared by the page's worker
// (`fixpt-worker.js`) and the build (`build.mjs`). See `docs/web.md`.
//
// `crates/fixpt-web` tells what each form does as lines on the standard
// output, each an event: U+001E, then a JSON object `{kind, text}`. Any
// other output is the program's own, told as `{kind: 'output', text}`.

import { WASI, MemFS, ExitError } from './wasi.js';

export { MemFS };

/** Where the module looks for the FX-26 front end's cached image. */
export const CACHE_HOME = '/cache';

/** Lines of bytes, split as they come, each handed to `line` decoded. */
function lineSplitter(line) {
  let pending = new Uint8Array(0);
  const dec = new TextDecoder();
  return {
    push(bytes) {
      const all = new Uint8Array(pending.length + bytes.length);
      all.set(pending);
      all.set(bytes, pending.length);
      let start = 0;
      for (let i = 0; i < all.length; i++) {
        if (all[i] === 10) {
          line(dec.decode(all.subarray(start, i)));
          start = i + 1;
        }
      }
      pending = all.slice(start);
    },
    flush() {
      if (pending.length) line(dec.decode(pending));
      pending = new Uint8Array(0);
    },
  };
}

/**
 * The functions compiled from cellular words (`fixpt_native::wasm`), in
 * `x`'s table: `install` compiles the module of `len` bytes at `ptr` in
 * `x`'s memory, instantiates it on that memory, and puts its `run` in a
 * free slot of the table (its index, or -1); `uninstall` takes one out, so
 * that the slot is reused and the module can be collected.
 */
/**
 * The module of `go(frame, f)`: `return_call_indirect` of function f of the
 * table it imports, `env.__indirect_function_table`, of type (i32) -> ().
 */
const GO = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
  // types: (i32) -> (), (i32, i32) -> ()
  0x01, 0x0a, 0x02, 0x60, 0x01, 0x7f, 0x00, 0x60, 0x02, 0x7f, 0x7f, 0x00,
  // import env.__indirect_function_table, a funcref table of at least 0
  0x02, 0x23, 0x01, 0x03, 0x65, 0x6e, 0x76, 0x19,
  ...new TextEncoder().encode('__indirect_function_table'), 0x01, 0x70, 0x00, 0x00,
  // one function, of type 1, exported as go
  0x03, 0x02, 0x01, 0x01,
  0x07, 0x06, 0x01, 0x02, 0x67, 0x6f, 0x00, 0x00,
  // local.get 0, local.get 1, return_call_indirect type 0 table 0
  0x0a, 0x0b, 0x01, 0x09, 0x00, 0x20, 0x00, 0x20, 0x01, 0x13, 0x00, 0x00, 0x0b,
]);

function jitTable(getExports) {
  const free = [];
  let env, fixpt;
  return {
    install(ptr, len) {
      const x = getExports();
      try {
        const table = x.__indirect_function_table;
        if (!env) {
          // `go(frame, f)`: a tail call of the table's function f, which
          // compiled code goes on through, to other words' code. This one
          // instance imports the table: V8 makes each change to a table
          // cost more for each instance that imported it.
          env = { memory: x.memory };
          fixpt = { go: new WebAssembly.Instance(new WebAssembly.Module(GO), { env: { __indirect_function_table: table } }).exports.go };
        }
        const bytes = new Uint8Array(x.memory.buffer, ptr >>> 0, len >>> 0).slice();
        const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), { env, fixpt });
        const i = free.length ? free.pop() : table.grow(1);
        table.set(i, inst.exports.run);
        return i;
      } catch (e) {
        console.warn(`fixpt: a compiled word refused: ${e.message ?? e}`);
        return -1;
      }
    },
    uninstall(i) {
      getExports().__indirect_function_table.set(i >>> 0, null);
      free.push(i >>> 0);
    },
  };
}

/**
 * The front end's module files, which the module does not carry
 * (`module_text!` in `fixpt-fx26`), written into `fs` under
 * `/fixpt/sources`, where it reads them: from `bytes`, a bundle of each
 * file after a line `\0name` (`web/build.mjs`). Wanted only to make the
 * front end's image.
 */
export function unbundle(bytes, fs) {
  const text = new TextDecoder().decode(bytes);
  for (const part of text.split('\0').slice(1)) {
    const nl = part.indexOf('\n');
    fs.writeFile(`/fixpt/sources/${part.slice(0, nl)}`, new TextEncoder().encode(part.slice(nl + 1)));
  }
}

/**
 * The module `wasm` (a WebAssembly.Module, or its bytes) instantiated.
 * `onEvent({kind, text})` is told each event as it happens. `fs` is the
 * file system the module sees (a MemFS); `env`, more of its environment.
 * `interrupted()`, asked at each time slice's end, says whether to stop
 * the program running (nonzero: stop).
 */
export async function instantiate(wasm, { onEvent = () => {}, fs = new MemFS(), env = {}, interrupted = () => 0 } = {}) {
  const out = lineSplitter((l) => {
    if (l.startsWith('\u001e')) {
      try { onEvent(JSON.parse(l.slice(1))); return; } catch { /* not ours after all */ }
    }
    onEvent({ kind: 'output', text: l + '\n' });
  });
  const err = lineSplitter((l) => onEvent({ kind: 'stderr', text: l + '\n' }));
  const wasi = new WASI({
    args: ['fixpt'],
    env: { HOME: '/home', XDG_CACHE_HOME: CACHE_HOME, ...env },
    fs,
    stdout: (b) => out.push(b),
    stderr: (b) => err.push(b),
  });
  const module = wasm instanceof WebAssembly.Module ? wasm : await WebAssembly.compile(wasm);
  let x;
  const jit = jitTable(() => x);
  const imports = { ...wasi.imports, fixpt: { jit_install: jit.install, jit_uninstall: jit.uninstall, interrupted } };
  const instance = await WebAssembly.instantiate(module, imports);
  x = instance.exports;
  wasi.setMemory(x.memory);
  x.__wasm_call_ctors?.();

  const call = (fn, text) => {
    const bytes = new TextEncoder().encode(text);
    const ptr = x.fixpt_web_buffer(bytes.length) >>> 0;
    new Uint8Array(x.memory.buffer, ptr, bytes.length).set(bytes);
    try {
      return fn(bytes.length);
    } catch (e) {
      // A panic (`unreachable`), or the host's stack exhausted: the
      // module may not be used again.
      const why = e instanceof ExitError ? `the module exited (${e.code})` : `the module stopped: ${e.message ?? e}`;
      onEvent({ kind: 'error', text: why });
      return -1;
    } finally {
      out.flush();
      err.flush();
    }
  };

  return {
    fs,
    /** A session on `machine` ('' for the default): 0 if started. */
    start: (machine = '') => call(x.fixpt_web_start, machine),
    /** `text`'s forms run: 0 if all ran, 1 if one failed, -1 if the module stopped. */
    eval: (text) => call(x.fixpt_web_eval, text),
    /** What to say about `text`, still being typed: one `notes` event,
     * its text a JSON array of {message, error, from, to}. Keeps nothing. */
    notes: (text) => call(x.fixpt_web_notes, text),
    /** Bytes of linear memory now. */
    memoryBytes: () => x.memory.buffer.byteLength,
  };
}
