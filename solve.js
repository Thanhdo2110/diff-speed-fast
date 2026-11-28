// solve.js — a faster drop-in for makefun-diff 1.0.0 (the house entry).
// Same rule, same answer, fewer allocations:
//   1. every line is interned to an int id once, so the Myers search compares ints;
//   2. the search runs on typed arrays: one live V row (x per diagonal) plus per-d
//      snapshot rows (x and move kind), which replace the baseline's per-step path
//      objects and its linked component lists;
//   3. the edit runs are rebuilt by walking the snapshots back from the finish, and
//      adjacent same-kind moves are merged exactly as the baseline's paths merge them.
// The patch writer is makefun-diff 1.0.0's own, word for word.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

const DELC = 1;   // packed kind codes
const INSC = 2;
const INITC = 3;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(`${parts[i]}\n`);
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

// ---------------------------------------------------------------- the search (same rule, typed arrays)

/**
 * The runs of the edit script of the middle of A into B: [{ kind, count }], in order.
 * A and B are int-id arrays; only [aLo, aHi) of A and [bLo, bHi) of B are searched.
 * Myers's greedy search with make.fun's tie-break: the candidate further into the old
 * text wins, and the deletion when both reach one point; no edge diagonal is pruned;
 * after each move the path keeps every equal line it can.
 */
function editRuns(A, B, aLo, aHi, bLo, bHi) {
  const oldLen = aHi - aLo;
  const newLen = bHi - bLo;
  const maxEdit = oldLen + newLen;
  const offset = maxEdit + 1;
  const UNSET = -2147483648;

  // Every step of the winning path lands on diagonal kEnd = oldLen - newLen (the finish
  // point is exactly (oldLen-1, newLen-1)), so a point at step d more than U - d edits
  // away from kEnd cannot reach the finish within U edits in total; it is dead whenever
  // the whole script fits in U edits. Searching only that band is the baseline's search
  // minus its provably dead diagonals: every in-band point's parents are in-band at the
  // step before, read and cleared exactly as the baseline clears them, so every value
  // and tie-break is unchanged. U starts at a generous guess and doubles on a miss; the
  // truth found on the wider attempt is identical, and a miss costs its own bounded work.
  const kEnd = oldLen - newLen;
  const guessU = Math.min(maxEdit, (((oldLen + newLen) / 10) | 0) + 4);

  for (let U = guessU; ; U *= 2) {
    if (U > maxEdit) U = maxEdit;
    const fin = attempt(U);
    if (fin !== null) return fin;
    if (U >= maxEdit) throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  function attempt(U) {
    const V = new Int32Array(2 * maxEdit + 3).fill(UNSET);
    // One move-kind byte per searched (d, k): row d lives at d*d, cell k + d.
    let kinds = new Uint8Array(1 << 16);
    let kindsCap = kinds.length;

    /** The initial path on diagonal 0: every line equal in both from the start, as far as it can. */
    let newPos = -1;
    let oldPos = -1;
    let common = 0;
    while (newPos + 1 < newLen && oldPos + 1 < oldLen && A[aLo + oldPos + 1] === B[bLo + newPos + 1]) {
      newPos++; oldPos++; common++;
    }
    if (oldPos + 1 >= oldLen && newPos + 1 >= newLen) {
      return common > 0 ? [{ kind: KEEP, count: common }] : [];
    }
    V[offset] = oldPos;

    for (let d = 1; d <= U; d++) {
      const need = (d + 1) * (d + 1);
      if (need > kindsCap) {
        let cap = kindsCap;
        while (cap < need) cap *= 2;
        const grown = new Uint8Array(cap);
        grown.set(kinds);
        kinds = grown; kindsCap = cap;
      }
      const base = d * d;
      // The dead diagonals: |kEnd - k| > U - d cannot reach the finish.
      let kLo = kEnd - (U - d); if (kLo < -d) kLo = -d;
      let kHi = kEnd + (U - d); if (kHi > d) kHi = d;
      if (((kLo - d) & 1) !== 0) kLo++;   // a reachable point has k = d (mod 2)
      const clearLo = offset + kLo - 1;   // the first remove candidate of this step
      let idx = offset + kLo;
      for (let k = kLo; k <= kHi; k += 2, idx += 2) {
        // The remove candidate: slot k - 1, read here, cleared after this step (nothing
        // re-reads it before then). The add candidate: slot k + 1, left standing.
        const xRemove = V[idx - 1];
        const xAdd = V[idx + 1];
        const canRemove = xRemove !== UNSET && xRemove + 1 < oldLen;
        const canAdd = xAdd !== UNSET && xAdd - k < newLen;
        let kind, x;
        if (canRemove && (!canAdd || xRemove + 1 >= xAdd)) { kind = DELC; x = xRemove + 1; }
        else if (canAdd) { kind = INSC; x = xAdd; }
        else { V[idx] = UNSET; continue; }
        // Keep every line equal in both as far as it can (the snake).
        let np = x - k;
        while (np + 1 < newLen && x + 1 < oldLen && A[aLo + x + 1] === B[bLo + np + 1]) { x++; np++; }
        kinds[base + (k + d)] = kind;
        V[idx] = x;
        if (x + 1 >= oldLen && np + 1 >= newLen) {
          return finish(d, k, kinds);
        }
      }
      // Clear every slot this step read as a remove candidate (k - 1 for k in the band).
      for (let ci = clearLo; ci < idx - 1; ci += 2) V[ci] = UNSET;
    }
    return null;
  }

  /** The runs of the edit script, rebuilt from the finish (d, k) over the kinds. */
  function finish(d, k, kinds) {
    // Walk the kinds back to the start, collecting the chain of (d, k, kind).
    const chain = [];
    for (; d > 0; d--) {
      const kind = kinds[d * d + k + d];
      chain.push(kind, k);
      k = kind === DELC ? k - 1 : k + 1;
    }
    // Simulate the chain forward: the initial snake (d = 0, diagonal 0), then each
    // move and its maximal snake.
    const runs = [];
    let x = -1;   // old lines consumed - 1, after the step's snake
    let y = -1;   // new lines consumed - 1, after the step's snake
    while (x + 1 < oldLen && y + 1 < newLen && A[aLo + x + 1] === B[bLo + y + 1]) { x++; y++; }
    if (x >= 0) pushRun(runs, KEEP, x + 1);
    for (let i = chain.length - 2; i >= 0; i -= 2) {
      const kind = chain[i];
      const k = chain[i + 1];
      const ax = kind === DELC ? x + 1 : x;
      const ay = kind === INSC ? y + 1 : y;
      let nx = ax;
      let ny = ay;
      while (nx + 1 < oldLen && ny + 1 < newLen && A[aLo + nx + 1] === B[bLo + ny + 1]) { nx++; ny++; }
      const keep = nx - ax;
      pushRun(runs, kind === DELC ? DELETE : INSERT, 1);
      if (keep > 0) pushRun(runs, KEEP, keep);
      x = nx; y = ny;
    }
    return runs;
  }

  function pushRun(runs, kind, count) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
}

// ---------------------------------------------------------------- the patch

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`;
}

/** make.fun's own patch of input.old into input.new (the header). */
export function diffPatch(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  // Intern every line to an int id: two ids are equal exactly when their lines are.
  const map = new Map();
  const idA = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    let id = map.get(a[i]);
    if (id === undefined) { id = map.size; map.set(a[i], id); }
    idA[i] = id;
  }
  const idB = new Int32Array(m);
  for (let i = 0; i < m; i++) {
    let id = map.get(b[i]);
    if (id === undefined) { id = map.size; map.set(b[i], id); }
    idB[i] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && idA[prefix] === idB[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && idA[n - 1 - suffix] === idB[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(idA, idB, prefix, n - suffix, prefix, m - suffix));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  return diffPatch(input);
}
