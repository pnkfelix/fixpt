// FX-26 in a web page (`docs/web.md`): a session of the fixpt toolchain,
// compiled to WebAssembly, running in a worker of its own.
//
//     import { Fixpt } from './fixpt.js';
//     const fx = await Fixpt.start();                  // or {machine: 'rs-scheme-vm'}
//     await fx.eval('(define sq (subr pure (int) int) (lambda (x) (* x x)))', (e) => console.log(e));
//     await fx.eval('(sq 7)', (e) => console.log(e.kind, e.text));   // checked : int ! …, value 49
//
// Each event is {kind, text}: `checked` (a form's type and effect, before it
// runs), `printed`, `value`, `error`, `output` (the program's own) or
// `note`. `eval` resolves to 0 if every form ran, 1 if one failed, -1 if
// the session stopped (then `restart`).

const here = new URL('.', import.meta.url);

/** A module worker running `url`: from another origin (a page that embeds
 * the distribution from where it is served), by a module of the page's own
 * that imports it, as a browser runs no worker script of another origin.
 * The distribution's server must then allow the page's origin (CORS). */
function worker(url) {
  if (url.origin === location.origin) return new Worker(url, { type: 'module' });
  const shim = URL.createObjectURL(new Blob([`import ${JSON.stringify(url.href)};`], { type: 'text/javascript' }));
  return new Worker(shim, { type: 'module' });
}

export class Fixpt {
  /** A session, started: `machine` one of `fixpt-web`'s machines ('' the
   * default); `base` where the distribution is (this script's directory);
   * `onProgress(text)` told as it loads; `steps` each form's step limit, a
   * number or 'none' ('' the default, 20 million). */
  static async start({ machine = '', base = here, onProgress = () => {}, steps = '' } = {}) {
    const fx = new Fixpt(machine, base, onProgress, steps);
    await fx.ready;
    return fx;
  }

  constructor(machine, base, onProgress, steps = '') {
    this.machine = machine;
    this.steps = String(steps);
    this.base = String(base);
    this.onProgress = onProgress;
    this.queue = Promise.resolve();
    // Entries asked for before a `stop` are not run: those of an earlier
    // generation.
    this.generation = 0;
    // Shared with the worker where the page may share memory (it is
    // cross-origin isolated): `stop` sets it, and the program running
    // stops at its next time slice, the session kept.
    this.stopFlag = globalThis.crossOriginIsolated && typeof SharedArrayBuffer === 'function' ? new Int32Array(new SharedArrayBuffer(4)) : null;
    this.spawn();
  }

  spawn() {
    this.worker = worker(new URL('fixpt-worker.js', here));
    this.pending = new Map();
    this.nextId = 1;
    this.notesBusy = false;
    this.ready = new Promise((ok, no) => {
      this.worker.onmessage = ({ data }) => {
        if (data.type === 'progress') this.onProgress(data.text);
        else if (data.type === 'ready') { this.machine = data.machine; this.startMs = data.ms; ok(this); }
        else if (data.type === 'failed') no(new Error(data.text));
        else if (data.type === 'event') this.pending.get(data.id)?.onEvent(data.event);
        else if (data.type === 'done') { const p = this.pending.get(data.id); this.pending.delete(data.id); p?.done(data.status); }
      };
      this.worker.onerror = (e) => no(new Error(e.message || 'the worker failed'));
    });
    this.worker.postMessage({ type: 'start', base: this.base, machine: this.machine, steps: this.steps, stopFlag: this.stopFlag });
  }

  /** `text`'s forms run in the session, after any entry before it; each
   * event handed to `onEvent` as it happens. */
  eval(text, onEvent = () => {}) {
    const generation = this.generation;
    const run = () => generation !== this.generation ? (onEvent({ kind: 'note', text: 'not run: stopped' }), 1) : new Promise((done) => {
      const id = this.nextId++;
      this.pending.set(id, { onEvent, done });
      this.worker.postMessage({ type: 'eval', id, text });
    });
    const p = this.queue.then(() => this.ready).then(run);
    this.queue = p.catch(() => {});
    return p;
  }

  /** The entry running stopped, its definitions and the session's kept:
   * it ends with the error `interrupted` once its own code runs (the front
   * end's checking is not stopped midway), and the entries waiting behind
   * it are not run (they resolve to 1, with a note). Where
   * the page cannot share memory with the worker (it is not cross-origin
   * isolated), or the machine does not poll (`rs-scheme-vm`,
   * `fx-ast-eval`), `restart` instead. Whether the session was kept. */
  async stop() {
    if (this.stopFlag && this.machine.startsWith('fx-cells-')) {
      this.generation++;
      Atomics.store(this.stopFlag, 0, 1);
      return true;
    }
    await this.restart();
    return false;
  }

  /** The session stopped, whatever it is doing, and a new one started:
   * its definitions are gone. Entries waiting resolve to -1. */
  /** What to say about `text`, an entry still being typed: an array of
   * {message, error, from, to} (`from` and `to` in characters, absent where
   * a note is about no particular ones). Not queued behind entries, and
   * keeps nothing. Only the newest request waits: one the reader has typed
   * past resolves to null without being asked. */
  notes(text) {
    this.notesWaiting?.done(null);
    return new Promise((done) => {
      this.notesWaiting = { text, done };
      this.ready.then(() => this.askNotes(), () => this.notesWaiting?.done(null));
    });
  }

  askNotes() {
    if (this.notesBusy || !this.notesWaiting) return;
    const { text, done } = this.notesWaiting;
    this.notesWaiting = null;
    this.notesBusy = true;
    const id = this.nextId++;
    let notes = [];
    this.pending.set(id, {
      onEvent: (e) => { if (e.kind === 'notes') notes = JSON.parse(e.text); },
      done: () => { this.notesBusy = false; done(notes); this.askNotes(); },
    });
    this.worker.postMessage({ type: 'notes', id, text });
  }

  restart() {
    this.worker.terminate();
    for (const p of this.pending.values()) { p.onEvent({ kind: 'note', text: 'stopped' }); p.done(-1); }
    this.queue = Promise.resolve();
    this.spawn();
    return this.ready;
  }

  terminate() { this.worker.terminate(); }
}
