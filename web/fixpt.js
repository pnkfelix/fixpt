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

export class Fixpt {
  /** A session, started: `machine` one of `fixpt-web`'s machines ('' the
   * default); `base` where the distribution is (this script's directory);
   * `onProgress(text)` told as it loads. */
  static async start({ machine = '', base = here, onProgress = () => {} } = {}) {
    const fx = new Fixpt(machine, base, onProgress);
    await fx.ready;
    return fx;
  }

  constructor(machine, base, onProgress) {
    this.machine = machine;
    this.base = String(base);
    this.onProgress = onProgress;
    this.queue = Promise.resolve();
    this.spawn();
  }

  spawn() {
    this.worker = new Worker(new URL('fixpt-worker.js', here), { type: 'module' });
    this.pending = new Map();
    this.nextId = 1;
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
    this.worker.postMessage({ type: 'start', base: this.base, machine: this.machine });
  }

  /** `text`'s forms run in the session, after any entry before it; each
   * event handed to `onEvent` as it happens. */
  eval(text, onEvent = () => {}) {
    const run = () => new Promise((done) => {
      const id = this.nextId++;
      this.pending.set(id, { onEvent, done });
      this.worker.postMessage({ type: 'eval', id, text });
    });
    const p = this.queue.then(() => this.ready).then(run);
    this.queue = p.catch(() => {});
    return p;
  }

  /** The session stopped, whatever it is doing, and a new one started:
   * its definitions are gone. Entries waiting resolve to -1. */
  restart() {
    this.worker.terminate();
    for (const p of this.pending.values()) { p.onEvent({ kind: 'note', text: 'stopped' }); p.done(-1); }
    this.queue = Promise.resolve();
    this.spawn();
    return this.ready;
  }

  terminate() { this.worker.terminate(); }
}
