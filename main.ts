// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Strategy (written from scratch for this entry):
//   1. Exact line solving: for every row/column, a forward/backward DP over
//      the clue's blocks computes, for each cell, whether every placement
//      consistent with the known cells agrees it is filled or empty.
//   2. Propagation to a fixed point over dirty rows/columns.
//   3. Depth-first search: at a stuck node, branch on the most constrained
//      line (fewest unknown cells), enumerating all of its consistent
//      placements and recursing on each. If a line has too many placements
//      to enumerate, fall back to branching on a single cell of that line.
//   4. Work is budgeted in counted DP operations, never by the wall clock,
//      so two executions write identical bytes. A puzzle that exhausts its
//      budget is answered with its best partial grid (unknowns empty),
//      which is always a well-formed answer.
//
// Input:  /input/<id>/puzzle.txt  (MAKEFUN_INPUT_DIR or /input)
// Output: /output/<id>/solution.txt (MAKEFUN_OUTPUT_DIR or /output)
//   one line per row, '#' filled, '.' empty, newline after each line.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line solving
// ---------------------------------------------------------------------------

// Scratch space shared by the line routines, sized for the largest line.
class LineWork {
  constructor(maxL, maxK) {
    this.maxL = maxL;
    this.maxK = maxK;
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 2));
    this.cnt = new Float64Array((maxK + 1) * (maxL + 1));
    this.cntFwd = new Float64Array((maxK + 1) * (maxL + 1));
    this.cntBwd = new Float64Array((maxK + 1) * (maxL + 2));
    this.emptyPre = new Int32Array(maxL + 1);
    this.filledPre = new Int32Array(maxL + 1);
  }

  // Prefix counts of EMPTY / FILLED in `line` (length L).
  prefixes(line, L) {
    const ep = this.emptyPre;
    const fp = this.filledPre;
    ep[0] = 0;
    fp[0] = 0;
    for (let i = 0; i < L; i++) {
      ep[i + 1] = ep[i] + (line[i] === EMPTY ? 1 : 0);
      fp[i + 1] = fp[i] + (line[i] === FILLED ? 1 : 0);
    }
  }

  // fwd[j*(L+1)+i]: blocks 0..j-1 fit inside [0, i) respecting known cells.
  // bwd[j*(L+2)+i]: blocks j..k-1 fit inside [i, L).
  // Returns false when no placement fits at all.
  tables(line, clue, L) {
    const k = clue.length;
    const W1 = L + 1;
    const W2 = L + 2;
    const fwd = this.fwd;
    const bwd = this.bwd;
    // The tables are shared scratch reused across calls (and across line
    // lengths): entries the loops below never write (e.g. fwd[j*W1+0],
    // bwd[j*W2+L] for j < k) must read 0, not a stale value from an
    // earlier call, so zero the whole tables first.
    fwd.fill(0);
    bwd.fill(0);
    const ep = this.emptyPre;
    const fp = this.filledPre;
    const noEmpty = (a, b) => ep[b] - ep[a] === 0;
    const noFilled = (a, b) => fp[b] - fp[a] === 0;

    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        if (!ok) {
          const s = i - len;
          if (s >= 0 && noEmpty(s, i)) {
            if (j === 1) ok = fwd[s] === 1;
            else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
          }
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        if (!ok) {
          const e = i + len;
          if (e <= L && noEmpty(i, e)) {
            if (j === k - 1) ok = bwd[k * W2 + e] === 1;
            else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
          }
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    return true;
  }

  // Solve one line exactly: write the cells every consistent placement
  // agrees on into `out` (UNKNOWN where placements disagree).
  // Returns false on contradiction.
  solveLine(line, clue, L, out) {
    const k = clue.length;
    const W1 = L + 1;
    const W2 = L + 2;
    this.prefixes(line, L);
    if (!this.tables(line, clue, L)) return false;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const ep = this.emptyPre;
    const noEmpty = (a, b) => ep[b] - ep[a] === 0;

    // canEmpty[c]: some placement leaves c empty.
    // fillMark: difference array; cell c is filled in some placement
    // exactly when the running sum over placements covering c is > 0.
    const canEmpty = new Uint8Array(L);
    const fillMark = new Int32Array(L + 1);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left =
          j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1
            ? bwd[k * W2 + e] === 1
            : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  // Per-cell marginals of one line under the uniform distribution over
  // its placements consistent with the known cells: P(cell is filled).
  // Counting DP (doubles; counts are huge, but ratios stay accurate).
  // Returns {marg: Float64Array(L), total: number}. total is 0 when no
  // placement fits (a contradiction).
  lineMarginals(line, clue, L) {
    const k = clue.length;
    const W1 = L + 1;
    const W2 = L + 2;
    this.prefixes(line, L);
    const ep = this.emptyPre;
    const fp = this.filledPre;
    const noEmpty = (a, b) => ep[b] - ep[a] === 0;
    const noFilled = (a, b) => fp[b] - fp[a] === 0;
    const cf = this.cntFwd;
    const cb = this.cntBwd;
    cf.fill(0);
    cb.fill(0);
    for (let i = 0; i <= L; i++) cf[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let v = line[i - 1] !== FILLED ? cf[base + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) v += cf[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += cf[prev + s - 1];
        }
        cf[base + i] = v;
      }
    }
    const total = cf[k * W1 + L];
    const marg = new Float64Array(L);
    if (total <= 0) return { marg, total: 0 };
    for (let i = 0; i <= L; i++) cb[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let v = line[i] !== FILLED ? cb[base + i + 1] : 0;
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) v += cb[k * W2 + e];
          else if (e < L && line[e] !== FILLED) v += cb[next + e + 1];
        }
        cb[base + i] = v;
      }
    }
    // filled[c] = sum over blocks j and starts s covering c of
    // (ways before the block) x (ways after the block).
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left =
          j === 0 ? (noFilled(0, s) ? 1 : 0) : s >= 1 && line[s - 1] !== FILLED ? cf[j * W1 + s - 1] : 0;
        if (left === 0) continue;
        const e = s + len;
        const right =
          j === k - 1
            ? noFilled(e, L)
              ? 1
              : 0
            : e < L && line[e] !== FILLED
              ? cb[(j + 1) * W2 + e + 1]
              : 0;
        if (right === 0) continue;
        const w = left * right;
        for (let c = s; c < e; c++) marg[c] += w;
      }
    }
    for (let c = 0; c < L; c++) marg[c] /= total;
    return { marg, total };
  }

  // Number of placements of `clue` on `line` consistent with known cells,
  // capped: returns cap+1 when the true count exceeds cap.
  countPlacements(line, clue, L, cap) {
    const k = clue.length;
    const W1 = L + 1;
    this.prefixes(line, L);
    const ep = this.emptyPre;
    const fp = this.filledPre;
    const noEmpty = (a, b) => ep[b] - ep[a] === 0;
    const noFilled = (a, b) => fp[b] - fp[a] === 0;
    const cnt = this.cnt;
    // Shared scratch again: cnt[j*W1+0] is never written by the loops
    // below, so it must read 0, not a stale count from an earlier call.
    cnt.fill(0);
    for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let v = line[i - 1] !== FILLED ? cnt[base + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) v += cnt[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += cnt[prev + s - 1];
        }
        cnt[base + i] = v > cap ? cap + 1 : v;
      }
    }
    return cnt[k * W1 + L];
  }
}

// ---------------------------------------------------------------------------
// Puzzle solver
// ---------------------------------------------------------------------------

class PuzzleSolver {
  constructor(width, height, rows, cols) {
    this.W = width;
    this.H = height;
    this.rows = rows;
    this.cols = cols;
    this.work = new LineWork(
      Math.max(width, height),
      Math.max(...rows.map((r) => r.length), ...cols.map((c) => c.length), 1),
    );
    this.lineBuf = new Int8Array(Math.max(width, height));
    this.lineOut = new Int8Array(Math.max(width, height));
    // Work budget, counted in DP operations (one solveLine or one
    // countPlacements call = 1 unit). Never the wall clock: deterministic.
    this.budget = 0;
    this.used = 0;
    this.outOfBudget = false;
  }

  // Propagate to a fixed point. `grid` is changed in place.
  // rowDirty/colDirty mark lines to (re)check; null means all dirty.
  // Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  propagate(grid, rowDirty, colDirty) {
    const { W, H, rows, cols, work } = this;
    const rd = rowDirty ?? new Uint8Array(H).fill(1);
    const cd = colDirty ?? new Uint8Array(W).fill(1);
    const buf = this.lineBuf;
    const out = this.lineOut;
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rd[y]) continue;
        rd[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          buf[x] = grid[y * W + x];
          if (buf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.used > this.budget) {
          this.outOfBudget = true;
          return 'budget';
        }
        if (!work.solveLine(buf, rows[y], W, out)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (out[x] !== buf[x]) {
            grid[y * W + x] = out[x];
            cd[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!cd[x]) continue;
        cd[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          buf[y] = grid[y * W + x];
          if (buf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.used > this.budget) {
          this.outOfBudget = true;
          return 'budget';
        }
        if (!work.solveLine(buf, cols[x], H, out)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (out[y] !== buf[y]) {
            grid[y * W + x] = out[y];
            rd[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    // Full grid: never trust the propagation alone — verify every clue.
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  // Whether a complete grid satisfies every row and column clue.
  verify(grid) {
    const { W, H, rows, cols } = this;
    const lineClue = (get, n) => {
      const out = [];
      let run = 0;
      for (let i = 0; i < n; i++) {
        if (get(i) === FILLED) run++;
        else if (run > 0) {
          out.push(run);
          run = 0;
        }
      }
      if (run > 0) out.push(run);
      return out;
    };
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) {
      if (!same(lineClue((x) => grid[y * W + x], W), rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      if (!same(lineClue((y) => grid[y * W + x], H), cols[x])) return false;
    }
    return true;
  }

  // One trial: `grid` with `cell` set to `value`, propagated from just
  // that cell's row and column. {grid, status}.
  trial(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    const { W, H } = this;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const st = this.propagate(g, dr, dc);
    return { grid: g, status: st };
  }

  // Probing on `grid` (changed in place), which must already be at a
  // line-solving fixed point: every unknown cell is tried both ways. A
  // value that contradicts is ruled out (the other is set, with the whole
  // propagated trial grid adopted); the cells both trials agree on are
  // set. Repeats until a full pass moves nothing.
  // Returns 'solved' | 'stuck' | 'contradiction' | 'budget'. A 'budget'
  // trial is inconclusive, never a contradiction.
  probe(grid) {
    const { W, H } = this;
    for (let pass = 0; ; pass++) {
      // Order the unknown cells most-constrained first: a cell on a line
      // with few unknowns is the most likely to contradict or agree.
      const rowUnk = new Int32Array(H);
      const colUnk = new Int32Array(W);
      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          if (grid[y * W + x] === UNKNOWN) {
            rowUnk[y]++;
            colUnk[x]++;
          }
        }
      }
      const cells = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const y = (i / W) | 0;
        const x = i % W;
        cells.push([Math.min(rowUnk[y], colUnk[x]), i]);
      }
      cells.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      let moved = false;
      for (const [, cell] of cells) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.outOfBudget) return 'budget';
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        const b = this.trial(grid, cell, EMPTY);
        if (b.status === 'solved') {
          grid.set(b.grid);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') {
          return 'contradiction';
        }
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          moved = true;
          continue;
        }
        if (b.status === 'contradiction') {
          grid.set(a.grid);
          moved = true;
          continue;
        }
        let agreed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            agreed = true;
          }
        }
        if (agreed) {
          moved = true;
          const st = this.propagate(grid, null, null);
          if (st === 'solved') return 'solved';
          if (st === 'contradiction') return 'contradiction';
          if (st === 'budget') return 'budget';
          break; // grid changed: rebuild the cell order and start a new pass
        }
      }
      if (!moved) return 'stuck';
      if (this.outOfBudget) return 'budget';
    }
  }

  // Combined per-cell beliefs from the row and column placement
  // distributions (belief propagation, one round): for each unknown cell,
  // P(filled) from its row's placements and from its column's placements,
  // combined as independent estimates. Also the line with the fewest
  // placements (for placement branching). Lines with no unknowns are
  // skipped. {belief: Float64Array, minLine: {isRow, index, total} | null}
  beliefs(grid) {
    const { W, H, rows, cols, work } = this;
    const belief = new Float64Array(W * H);
    const line = new Int8Array(Math.max(W, H));
    let minLine = null;
    for (let y = 0; y < H; y++) {
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        line[x] = grid[y * W + x];
        if (line[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++this.used > this.budget) {
        this.outOfBudget = true;
        return null;
      }
      const { marg, total } = work.lineMarginals(line, rows[y], W);
      if (total <= 0) return null; // contradiction (should not happen here)
      if (minLine === null || total < minLine.total) {
        minLine = { isRow: true, index: y, total };
      }
      for (let x = 0; x < W; x++) belief[y * W + x] = marg[x];
    }
    for (let x = 0; x < W; x++) {
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        line[y] = grid[y * W + x];
        if (line[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++this.used > this.budget) {
        this.outOfBudget = true;
        return null;
      }
      const { marg, total } = work.lineMarginals(line, cols[x], H);
      if (total <= 0) return null;
      if (minLine === null || total < minLine.total) {
        minLine = { isRow: false, index: x, total };
      }
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        if (grid[i] !== UNKNOWN) continue;
        const r = Math.min(0.999999999, Math.max(0.000000001, belief[i]));
        const c = Math.min(0.999999999, Math.max(0.000000001, marg[y]));
        const rc = r * c;
        belief[i] = rc / (rc + (1 - r) * (1 - c));
      }
    }
    return { belief, minLine };
  }

  // Settle a node: propagate to a fixed point, then probe. Returns
  // 'solved' | 'stuck' | 'contradiction' | 'budget'.
  settle(grid, rowDirty, colDirty) {
    const st = this.propagate(grid, rowDirty, colDirty);
    if (st !== 'stuck') return st;
    return this.probe(grid);
  }

  // The most constrained line: fewest unknown cells (> 0). Returns
  // {isRow, index, unknown} or null when the grid is full.
  pickLine(grid) {
    const { W, H } = this;
    let best = null;
    let bestUnknown = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && n < bestUnknown) {
        bestUnknown = n;
        best = { isRow: true, index: y, unknown: n };
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && n < bestUnknown) {
        bestUnknown = n;
        best = { isRow: false, index: x, unknown: n };
      }
    }
    return best;
  }

  // Enumerate the placements of one line (given as `line` + `clue`) that
  // agree with the known cells, calling `fn(placement)` for each, where
  // placement is a full Int8Array of FILLED/EMPTY for the line. Stops early
  // when fn returns false. Placements are produced in a fixed order.
  forEachPlacement(line, clue, L, fn) {
    const k = clue.length;
    const place = new Int8Array(L).fill(EMPTY);
    // Local prefix counts, NOT the shared LineWork scratch: fn recurses
    // into the solver (solveLine rewrites the shared prefixes), so the
    // closures below must not read shared arrays.
    const ep = new Int32Array(L + 1);
    const fp = new Int32Array(L + 1);
    for (let i = 0; i < L; i++) {
      ep[i + 1] = ep[i] + (line[i] === EMPTY ? 1 : 0);
      fp[i + 1] = fp[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => ep[b] - ep[a] === 0;
    const noFilled = (a, b) => fp[b] - fp[a] === 0;
    // A block may not cover a known EMPTY; a gap may not cover a known FILLED.
    const rec = (j, pos) => {
      if (j === k) {
        // pos may be L+1 when the last block ended exactly at the line's
        // end: the trailing gap is then empty, which is valid.
        if (pos > L || noFilled(pos, L)) return fn(place);
        return true;
      }
      const len = clue[j];
      // Latest start that still leaves room for the remaining blocks.
      let rest = 0;
      for (let t = j + 1; t < k; t++) rest += clue[t] + 1;
      const lastStart = L - len - rest;
      for (let s = pos; s <= lastStart; s++) {
        if (!noFilled(pos, s)) break; // a FILLED cell before s blocks later starts too
        if (line[s] === EMPTY) continue;
        if (!noEmpty(s, s + len)) continue;
        if (j > 0 && line[s - 1] === FILLED) continue;
        if (j === k - 1) {
          if (!noFilled(s + len, L)) continue;
        } else if (s + len >= L || line[s + len] === FILLED) {
          continue;
        }
        for (let c = s; c < s + len; c++) place[c] = FILLED;
        if (j < k - 1) place[s + len] = EMPTY;
        if (!rec(j + 1, s + len + 1)) return false;
        for (let c = s; c < s + len; c++) place[c] = EMPTY;
        if (j < k - 1) place[s + len] = EMPTY;
      }
      return true;
    };
    rec(0, 0);
  }

  // Depth-first search from `grid` (changed in place by settling at each
  // node; callers pass a copy). `rowDirty`/`colDirty` mark the lines the
  // parent's change can affect (null = all). Returns a solved grid or null.
  search(grid, rowDirty = null, colDirty = null, depth = 0) {
    // propagate() clears the flags it processes, so work on copies: the
    // caller's arrays stay valid for the next sibling branch.
    const rd0 = rowDirty ? rowDirty.slice() : null;
    const cd0 = colDirty ? colDirty.slice() : null;
    let status = this.propagate(grid, rd0, cd0);
    let unknown = 0;
    if (status === 'stuck') {
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
      // Probing is powerful when the grid is nearly settled (it cracked
      // the 44x43 practice puzzle from 1874 unknowns to 26) but wasted
      // work on a wide-open grid (it moves ~nothing on the 60-70 tier),
      // so probe at the root and only while few cells are unknown.
      if (depth === 0 || unknown <= 300) {
        status = this.probe(grid);
        if (status === 'stuck') {
          unknown = 0;
          for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
        }
      }
    }
    if (status === 'solved') return grid;
    if (status !== 'stuck') return null;
    if (this.outOfBudget) return null;
    // Remember the most-determined partial grid as a fallback answer.
    if (this.bestPartialUnknown === undefined || unknown < this.bestPartialUnknown) {
      this.bestPartialUnknown = unknown;
      this.bestPartial = grid.slice();
    }

    const { W, H } = this;
    const b = this.beliefs(grid);
    if (!b) return null;
    const { belief, minLine } = b;

    if (minLine !== null && minLine.total <= 24) {
      // A line with very few placements: branch over all of them.
      const L = minLine.isRow ? W : H;
      const clue = minLine.isRow ? this.rows[minLine.index] : this.cols[minLine.index];
      const line = new Int8Array(L);
      if (minLine.isRow) {
        for (let x = 0; x < W; x++) line[x] = grid[minLine.index * W + x];
      } else {
        for (let y = 0; y < H; y++) line[y] = grid[y * W + minLine.index];
      }
      let found = null;
      const rd = new Uint8Array(H);
      const cd = new Uint8Array(W);
      if (minLine.isRow) {
        rd.fill(0);
        cd.fill(1);
      } else {
        rd.fill(1);
        cd.fill(0);
      }
      this.forEachPlacement(line, clue, L, (placement) => {
        if (found || this.outOfBudget) return false;
        const g = grid.slice();
        if (minLine.isRow) {
          for (let x = 0; x < W; x++) g[minLine.index * W + x] = placement[x];
        } else {
          for (let y = 0; y < H; y++) g[y * W + minLine.index] = placement[y];
        }
        const sub = this.search(g, rd, cd, depth + 1);
        if (sub) {
          found = sub;
          return false;
        }
        return !this.outOfBudget;
      });
      return found;
    }

    // Otherwise branch on the unknown cell whose combined belief is most
    // extreme (closest to certain), trying the likely value first.
    let cell = -1;
    let bestScore = -1;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN) continue;
      const s = Math.abs(belief[i] - 0.5);
      if (s > bestScore) {
        bestScore = s;
        cell = i;
      }
    }
    if (cell < 0) return null;
    const first = belief[cell] >= 0.5 ? FILLED : EMPTY;
    const rd = new Uint8Array(H);
    const cd = new Uint8Array(W);
    rd[(cell / W) | 0] = 1;
    cd[cell % W] = 1;
    for (const v of [first, first === FILLED ? EMPTY : FILLED]) {
      if (this.outOfBudget) return null;
      const g = grid.slice();
      g[cell] = v;
      const sub = this.search(g, rd, cd, depth + 1);
      if (sub) return sub;
    }
    return null;
  }

  solve() {
    const grid = new Int8Array(this.W * this.H);
    const solved = this.search(grid);
    if (solved) return solved;
    // Budget exhausted or (should not happen) no solution: answer with the
    // best partial grid we reached, unknowns as empty — always well-formed.
    return this.bestPartial ?? grid;
  }
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.split('\n').filter((l) => l.trim().length > 0);
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function gridText(width, height, grid) {
  const out = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// Work budget per puzzle, scaled by size (cells). The 60-70 tier does not
// finish even at 1.2M units, so its budget is a hard cap on wasted work:
// the whole 10-puzzle set must stay far inside the 60 s wall (a timeout
// earns nothing), while the mid tier keeps room to crack via probing.
function budgetFor(width, height) {
  const cells = width * height;
  if (cells <= 700) return 120000;
  if (cells <= 1400) return 250000;
  if (cells <= 2600) return 500000;
  return 80000;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { width, height, rows, cols } = parsePuzzle(
    readFileSync(join(I, id, 'puzzle.txt'), 'utf8'),
  );
  const solver = new PuzzleSolver(width, height, rows, cols);
  solver.budget = budgetFor(width, height);
  const grid = solver.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(width, height, grid));
}
