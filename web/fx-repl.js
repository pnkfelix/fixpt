// <fx-repl>: an FX-26 REPL to put in any page (`docs/web.md`).
//
//     <script type="module" src="…/fx-repl.js"></script>
//     <fx-repl>
//     (define sq (subr pure (int) int) (lambda (x) (* x x)))
//     (sq 7)
//     </fx-repl>
//
// The element's text is a program, shown and run first; then the reader
// types more (Enter runs an entry whose brackets close; Shift+Enter is a
// new line; Up and Down recall entries). Each form shows its type and
// effect as soon as it is checked, then what it printed and its value.
// While an entry is typed, a line under it says what the checker finds:
// an error in a subform already finished (its text marked), what the
// argument at the cursor must be, or a finished expression's value where
// it may run early.
//
// Attributes:
//   machine  fx-cells-wasmjit (the default: the compiler written in
//            FX-26, its hot words compiled to WebAssembly; where the
//            browser has no tail calls, fx-cells-rsinterp),
//            fx-cells-rsinterp (the same, interpreted), rs-scheme-vm
//            (lowered by Rust: no front end to load, the quickest start)
//            or fx-ast-eval.
//   session  REPLs with the same name share one session, and so their
//            definitions, as a notebook's cells do: by default every REPL
//            of a page is in one, `page`. Each session is a worker.
//   run      `visible` (the default): start when first scrolled into view;
//            `load`: at once; `click`: when the reader asks.
//   steps    each form's step limit: a number, or `none` (as a whole
//            program run has; Stop then ends a loop). 20 million by
//            default.
//   src      a program's URL, run before the element's own text.
//   base     where the distribution is: by default, where this script is.
//   prompt   the prompt, `fx26> ` by default.
//   hints    `off`: no line of help while typing.
//
// Styled by custom properties: --fx-bg, --fx-fg, --fx-muted, --fx-accent,
// --fx-error, --fx-border, --fx-font, --fx-height; and parts `log`,
// `input`, `status`.

import { Fixpt } from './fixpt.js';

const here = new URL('.', import.meta.url);
const sessions = new Map();

/** The session named `name` on `machine`, started once and shared. */
function session(name, machine, base, steps, onProgress) {
  const key = `${name}\u0000${machine}\u0000${base}\u0000${steps}`;
  let s = sessions.get(key);
  if (!s) {
    const listeners = new Set();
    const fx = new Fixpt(machine, base, (t) => listeners.forEach((l) => l(t)), steps);
    s = { fx, listeners };
    sessions.set(key, s);
  }
  s.listeners.add(onProgress);
  return s;
}

/** Whether `text`'s brackets all close: outside strings, characters and
 * comments. Unbalanced closers count as closed (the reader says why). */
export function balanced(text) {
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (c === ';') { while (i < text.length && text[i] !== '\n') i++; }
    else if (c === '"') { for (i++; i < text.length && text[i] !== '"'; i++) if (text[i] === '\\') i++; if (i >= text.length) return false; }
    else if (c === '#' && text[i + 1] === '\\') i += 2;
    else if (c === '#' && text[i + 1] === '|') { const end = text.indexOf('|#', i + 2); if (end < 0) return false; i = end + 1; }
    else if (c === '(' || c === '[') depth++;
    else if (c === ')' || c === ']') depth = Math.max(0, depth - 1);
  }
  return depth === 0;
}

const style = `
:host { display: block; --fx-bg: #fbfaf7; --fx-fg: #1d1d1b; --fx-muted: #6b6a66; --fx-accent: #2a5db0; --fx-error: #b3261e;
  --fx-border: #d9d6cf; --fx-font: ui-monospace, "SF Mono", Menlo, Consolas, monospace; --fx-height: auto;
  color: var(--fx-fg); font: 13px/1.45 var(--fx-font); }
@media (prefers-color-scheme: dark) { :host { --fx-bg: #1b1c1e; --fx-fg: #e6e4df; --fx-muted: #9a978f; --fx-accent: #8ab4f8; --fx-error: #f28b82; --fx-border: #3a3b3e; } }
.box { background: var(--fx-bg); border: 1px solid var(--fx-border); border-radius: 6px; overflow: hidden; }
.log { margin: 0; padding: 8px 10px; max-height: var(--fx-height); overflow: auto; white-space: pre-wrap; word-break: break-word; }
.log:empty { display: none; }
.in { color: var(--fx-fg); } .in::before { content: attr(data-prompt); color: var(--fx-muted); }
.checked { color: var(--fx-accent); } .value { font-weight: 600; } .printed, .output { color: var(--fx-fg); }
.error { color: var(--fx-error); } .note, .stderr { color: var(--fx-muted); font-style: italic; }
.entry { display: flex; align-items: flex-start; gap: 6px; border-top: 1px solid var(--fx-border); padding: 6px 10px; }
.entry span { color: var(--fx-muted); padding-top: 2px; white-space: pre; }
textarea { flex: 1; border: 0; outline: 0; resize: none; background: transparent; color: inherit; font: inherit; padding: 2px 0; min-height: 1.45em; }
.hint { margin-top: -6px; padding: 0 10px 4px 10px; color: var(--fx-muted); white-space: pre-wrap; word-break: break-word; min-height: 1.45em; }
.hint:empty { display: none; } .hint .error { font-style: normal; } .hint mark { background: none; color: var(--fx-error); text-decoration: underline wavy var(--fx-error); }
.bar { display: flex; gap: 8px; align-items: center; padding: 4px 10px; border-top: 1px solid var(--fx-border); color: var(--fx-muted); font-size: 11px; }
.bar .status { flex: 1; } button { font: inherit; font-size: 11px; color: var(--fx-accent); background: none; border: 1px solid var(--fx-border); border-radius: 4px; padding: 1px 8px; cursor: pointer; }
button:hover { border-color: var(--fx-accent); } button[hidden] { display: none; }
`;

class FxRepl extends HTMLElement {
  connectedCallback() {
    if (this.shadowRoot) return;
    const root = this.attachShadow({ mode: 'open' });
    this.prompt = this.getAttribute('prompt') ?? 'fx26> ';
    root.innerHTML = `<style>${style}</style><div class="box">
      <pre class="log" part="log" role="log" aria-live="polite"></pre>
      <div class="entry"><span></span><textarea part="input" rows="1" spellcheck="false" autocapitalize="off" aria-label="FX-26 input"></textarea></div>
      <div class="hint" part="hint"></div>
      <div class="bar"><span class="status" part="status" aria-live="polite"></span><button class="go" hidden>Run</button><button class="stop" title="Stop the entry running; the definitions before it are kept">Stop</button><button class="clear">Clear</button></div></div>`;
    this.log = root.querySelector('.log');
    this.input = root.querySelector('textarea');
    this.status = root.querySelector('.status');
    this.hint = root.querySelector('.hint');
    this.hints = this.getAttribute('hints') !== 'off';
    // Under what is typed: past the prompt and the gap after it.
    this.hint.style.paddingLeft = `calc(16px + ${[...this.prompt].length}ch)`;
    root.querySelector('.entry span').textContent = this.prompt;
    this.history = [];
    this.at = 0;
    this.program = dedent(this.textContent);
    this.input.addEventListener('keydown', (e) => this.key(e));
    this.input.addEventListener('input', () => { this.fit(); this.soon(); });
    root.querySelector('.clear').onclick = () => { this.log.textContent = ''; };
    root.querySelector('.stop').onclick = () => this.stop();
    const go = root.querySelector('.go');
    go.onclick = () => { go.hidden = true; this.begin(); };
    const run = this.getAttribute('run') ?? 'visible';
    if (this.program) this.line('in', this.program);
    if (run === 'click') { go.hidden = false; this.say('Run starts FX-26 here (a download of some 8 MB, once)'); }
    else if (run === 'load' || !('IntersectionObserver' in window)) this.begin();
    else {
      const seen = new IntersectionObserver((es) => { if (es.some((e) => e.isIntersecting)) { seen.disconnect(); this.begin(); } });
      seen.observe(this);
    }
  }

  say(text) { this.status.textContent = text; }

  line(kind, text) {
    const d = document.createElement('div');
    d.className = kind;
    if (kind === 'in') d.dataset.prompt = this.prompt;
    d.textContent = text.replace(/\n$/, '');
    this.log.append(d);
    this.log.scrollTop = this.log.scrollHeight;
  }

  /** The hint line asked for once the reader pauses. */
  soon() {
    clearTimeout(this.timer);
    if (!this.input.value.trim()) { this.hint.textContent = ''; return; }
    if (this.hints && this.shared) this.timer = setTimeout(() => this.help(), 120);
  }

  /** The hint line: what the checker says of the entry being typed. */
  async help() {
    const text = this.input.value;
    const notes = await this.shared.fx.notes(text);
    // Typed past, or entered, meanwhile: a later answer will come.
    if (notes === null || text !== this.input.value) return;
    this.hint.textContent = '';
    for (const n of notes) {
      const d = document.createElement('div');
      d.className = n.error ? 'error' : 'note';
      if (n.from !== undefined) {
        // The characters it is about, as typed (`from`, `to` count
        // characters, not UTF-16 units).
        const chars = [...text];
        const mark = document.createElement('mark');
        mark.textContent = chars.slice(n.from, n.to).join('');
        d.append(mark, `: ${n.message}`);
      } else d.textContent = n.message;
      this.hint.append(d);
    }
  }

  fit() { this.input.style.height = 'auto'; this.input.style.height = `${this.input.scrollHeight}px`; }

  /** The session, started (once) and its program run. */
  begin() {
    if (this.started) return this.started;
    const machine = this.getAttribute('machine') ?? '';
    const base = new URL(this.getAttribute('base') ?? here, location.href).href;
    this.shared = session(this.getAttribute('session') ?? 'page', machine, base, this.getAttribute('steps') ?? '', (t) => this.say(t));
    this.say('loading FX-26…');
    this.started = (async () => {
      try {
        const fx = await this.shared.fx.ready;
        this.say(`FX-26 on ${fx.machine}, in WebAssembly`);
        const src = this.getAttribute('src');
        if (src) {
          const text = await (await fetch(new URL(src, location.href))).text();
          this.line('note', `; ${src}`);
          await this.run(text, false);
        }
        if (this.program) await this.run(this.program, false);
      } catch (e) {
        this.say('');
        this.line('error', `FX-26 could not start here: ${e.message}`);
      }
    })();
    return this.started;
  }

  /** `text` run, its events shown; shown as an entry first if `echo`. */
  async run(text, echo = true) {
    if (echo) this.line('in', text);
    const status = await this.shared.fx.eval(text, (e) => this.line(e.kind, e.text));
    if (status === -1) this.say('stopped: Stop starts a new session');
    return status;
  }

  async key(e) {
    const t = this.input;
    if (e.key === 'Enter' && !e.shiftKey && balanced(t.value)) {
      e.preventDefault();
      const text = t.value.trim();
      if (!text) return;
      this.history.push(text);
      this.at = this.history.length;
      t.value = '';
      this.fit();
      this.soon();
      await this.begin();
      await this.run(text);
    } else if (e.key === 'ArrowUp' && !t.value.slice(0, t.selectionStart).includes('\n') && this.at > 0) {
      e.preventDefault();
      t.value = this.history[--this.at];
      this.fit();
      this.soon();
    } else if (e.key === 'ArrowDown' && !t.value.slice(t.selectionEnd).includes('\n') && this.at < this.history.length) {
      e.preventDefault();
      t.value = this.history[++this.at] ?? '';
      this.fit();
      this.soon();
    }
  }

  async stop() {
    if (!this.shared) return;
    this.say('stopping…');
    // The entry running stopped, the session kept, where the page allows
    // (`Fixpt.stop`); else a new session.
    const { kept, replayed } = await this.shared.fx.stop();
    if (!kept) this.line('note', '; stopped: a new session, without the definitions before');
    else if (replayed) this.line('note', `; stopped: a new session, the ${replayed} ${replayed === 1 ? 'entry' : 'entries'} before run again`);
    this.say(`FX-26 on ${this.shared.fx.machine}, in WebAssembly`);
  }
}

/** `text` without its common indentation, and the blank lines at its ends. */
function dedent(text) {
  const lines = text.replace(/^\s*\n/, '').replace(/\s+$/, '').split('\n');
  const indent = Math.min(...lines.filter((l) => l.trim()).map((l) => l.match(/^\s*/)[0].length));
  return lines.map((l) => l.slice(Number.isFinite(indent) ? indent : 0)).join('\n');
}

if (!customElements.get('fx-repl')) customElements.define('fx-repl', FxRepl);
