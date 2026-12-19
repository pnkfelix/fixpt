#!/usr/bin/env node
// Tests of a web distribution (`docs/web.md`), as `web/build.mjs` wrote
// it, under Node:
//
//     node --stack-size=7000 web/test.mjs DIST
//
// Each session starts from the distribution's image, as a page's does,
// with the front end's sources only where the module asks for them (the
// worker's MemFS hook). It checks, on the machines a page uses:
//   - entries run, and a program loads a front-end module by name;
//   - the help as you type (`fixpt_web_notes`): the command-line REPL's
//     own cases (`fixpt-cli`, `fx26::speculative`);
//   - Stop (`interrupted`): a loop ends with `interrupted`, the front
//     end's checking is never stopped, and the definitions stay.
// Exits 1 if any check fails.

import { readFile } from 'node:fs/promises';
import { join } from 'node:path';
import { instantiate, MemFS, unbundle } from './fixpt-core.js';

const dist = process.argv[2];
if (!dist) {
  console.error('usage: node --stack-size=7000 web/test.mjs DIST');
  process.exit(2);
}
const manifest = JSON.parse(await readFile(join(dist, 'manifest.json'), 'utf8'));
const module = await WebAssembly.compile(await readFile(join(dist, manifest.wasm)));
const image = await readFile(join(dist, manifest.images[0].url));
const bundle = manifest.sources ? await readFile(join(dist, manifest.sources.url)) : null;

let failed = 0;
function check(what, ok, got) {
  if (!ok) failed++;
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}${ok ? '' : `: ${JSON.stringify(got)}`}`);
}

/** A session on `machine`, from the image; its sources fetched as the worker fetches them. */
async function session(machine) {
  let fetched = false;
  const fs = new MemFS((path, fs) => {
    if (fetched || !bundle || !path.startsWith('/fixpt/sources/')) return false;
    fetched = true;
    unbundle(bundle, fs);
    return true;
  });
  fs.writeFile(manifest.images[0].path, image);
  const events = [];
  let notes = null, polls = 0, stopAfter = Infinity;
  const s = await instantiate(module, {
    fs,
    env: { FIXPT_STEP_LIMIT: 'none' },
    onEvent: (e) => (e.kind === 'notes' ? (notes = JSON.parse(e.text)) : events.push(e)),
    interrupted: () => (++polls > stopAfter ? 1 : 0),
  });
  if (s.start(machine) !== 0) throw new Error(`${machine} did not start: ${JSON.stringify(events)}`);
  return {
    /** `text` run: its status, then its errors and values. */
    eval(text, stopAfterPolls = Infinity) {
      events.length = 0;
      polls = 0;
      stopAfter = stopAfterPolls;
      const status = s.eval(text);
      stopAfter = Infinity;
      return [status, events.filter((e) => e.kind === 'error' || e.kind === 'value').map((e) => e.text.trim()).join(' | ')];
    },
    notes(text) {
      notes = null;
      if (s.notes(text) !== 0) throw new Error(`notes: ${JSON.stringify(events)}`);
      return notes;
    },
    get fetched() { return fetched; },
  };
}

for (const machine of ['fx-cells-wasmjit', 'fx-cells-rsinterp']) {
  console.log(`# ${machine}`);
  const s = await session(machine);

  // Entries.
  check('a definition and a call', JSON.stringify([s.eval('(define sq (subr pure (int) int) (lambda (x) (* x x)))')[0], s.eval('(sq 7)')]) === '[0,[0,"49"]]', s.eval('(sq 7)'));
  check('no sources fetched yet', !s.fetched);
  const [st, out] = s.eval('(define cv (load-input "fx26:convention.fx")) ((with cv cv-read-clauses) nil)');
  check('a front-end module loaded by name', st === 0 && s.fetched, [st, out.slice(0, 200)]);

  // Help as you type: the CLI's cases.
  let n = s.notes('(+ 1 (car 5) ');
  check('notes: an error in a finished subform', n.length === 1 && n[0].error && n[0].from === 10 && n[0].to === 11, n);
  for (const t of ['(if', '(if #t', '(+ 1', '(lambda ((x int))']) {
    n = s.notes(t);
    check(`notes: no error closing off made: ${t}`, n.every((x) => !x.error), n);
  }
  check('notes: a finished form judged whole', s.notes('(+ 1 #t)')[0]?.error, s.notes('(+ 1 #t)'));
  check('notes: a value before Enter', s.notes('(+ (sq 3) 1)')[0]?.message === '= 10', s.notes('(+ (sq 3) 1)'));
  check('notes: the argument at the cursor', s.notes('(+ 1 ')[0]?.message === 'argument 2 of + wants int', s.notes('(+ 1 '));
  check('notes: what goes next', s.notes('(if ')[0]?.message === 'next: `(if test then else)`', s.notes('(if '));
  n = s.notes('(+ (string-length "héllo") (car 5) ');
  check('notes: spans in characters', n[0]?.error && [...'(+ (string-length "héllo") (car 5) '].slice(n[0].from, n[0].to).join('') === '5', n);
  check('notes: a definition typed is not kept', s.notes('(define z 4) (+ z 1)').length === 0 && s.eval('z')[0] === 1, s.eval('z'));

  // Stop.
  check('stop: a definition checked with Stop asked is made', s.eval('(define* spin (subr spin (int) int) (lambda (n) (spin (+ n 1))))', 0)[0] === 0);
  const stopped = s.eval('(spin 0)', 50);
  check('stop: a loop ends, interrupted', stopped[0] === 1 && /interrupted/.test(stopped[1]), stopped);
  check('stop: the definitions stay', JSON.stringify(s.eval('(+ (sq 7) 1)')) === '[0,"50"]', s.eval('(+ (sq 7) 1)'));
}

console.log(failed ? `${failed} failed` : 'all passed');
process.exit(failed ? 1 : 0);
