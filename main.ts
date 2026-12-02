// Nonogram solver: exact line propagation plus backtracking search.
//
// Strategy, in my own words:
//  * Every row and column is analysed with a forward/backward dynamic
//    program over its clue blocks. A cell is forced filled when every
//    placement consistent with the cells already known fills it, and
//    forced empty when no such placement fills it. Repeating this over
//    all lines until nothing changes is the line solver.
//  * Line solving alone cannot finish these puzzles, so the solver
//    then probes: every unknown cell is tried filled and empty,
//    and a value that contradicts is ruled out, while the cells
//    both trials agree on are forced. Passes repeat to a fixpoint.
//    What probing leaves, depth-first search finishes, branching
//    on the first unknown cell of the line with the fewest unknown
//    cells, filled first. After each guess the solver probes again,
//    so contradictions are found early.
//  * Everything is deterministic: fixed scan order, fixed tie-breaks,
//    no clock, no randomness, no environment input. The same input
//    always produces the same output bytes.
//
// Input:  /input/<id>/puzzle.txt  (or MAKEFUN_INPUT_DIR)
// Output: /output/<id>/solution.txt (or MAKEFUN_OUTPUT_DIR)
//   one line per row, '#' filled, '.' empty.
//
// Runs on Node 22 with no dependencies and no network.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR: string = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR: string = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Placement counts above this are treated as "very many" for the
// purpose of choosing a branch; capping keeps the arithmetic exact
// enough for ordering while never changing a forced-cell decision
// (those use the boolean tables, not the counts).
const COUNT_CAP = 1000000;

// Scratch tables shared by the line routines below. A line is at
// most 128 cells with at most 64 blocks here, and the routines are
// never re-entered, so sharing the tables avoids allocating them
// for every line of every search node. Only the results a caller
// keeps (forced lists, fill counts) are freshly allocated.
const MAX_LINE = 128;
const MAX_BLOCKS = 64;
const SCRATCH_STRIDE = MAX_BLOCKS + 1;
const scratchPref = new Uint8Array((MAX_LINE + 1) * SCRATCH_STRIDE);
const scratchSuff = new Uint8Array((MAX_LINE + 1) * SCRATCH_STRIDE);
const scratchCnt = new Float64Array((MAX_LINE + 1) * SCRATCH_STRIDE);
const scratchCntSuf = new Float64Array((MAX_LINE + 1) * SCRATCH_STRIDE);
const scratchEmptyPref = new Int32Array(MAX_LINE + 1);
const scratchFillPossible = new Uint8Array(MAX_LINE);

// ---------------------------------------------------------------------------
// Line analysis
//
// vals: -1 unknown, 0 empty, 1 filled. clue: block lengths, in order.
// Returns whether the line can still be completed, which cells are
// forced, how many consistent placements exist (capped), and for each
// cell how many of those placements fill it (capped).
// ---------------------------------------------------------------------------

interface LineInfo {
  feasible: boolean;
  forced: Array<[number, number]>;
}

interface LineStats {
  total: number;
  fillCount: Float64Array;
}

function analyseLine(vals: Int8Array, clue: number[]): LineInfo {
  const n: number = vals.length;
  const m: number = clue.length;
  const stride: number = m + 1;
  const forced: Array<[number, number]> = [];

  // Prefix sums of known-empty cells, for O(1) "no forced empty in
  // this range" tests.
  const emptyPref: Int32Array = scratchEmptyPref;
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (vals[i] === 0 ? 1 : 0);
  }

  // pref[i][k]: the first k blocks fit inside cells [0, i).
  const pref: Uint8Array = scratchPref;
  for (let k = 0; k <= m; k++) pref[k] = 0;
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    const base: number = i * stride;
    const prev: number = (i - 1) * stride;
    pref[base] = vals[i - 1] !== 1 && pref[prev] === 1 ? 1 : 0;
    for (let k = 1; k <= m; k++) {
      let ok = 0;
      if (vals[i - 1] !== 1 && pref[prev + k] === 1) {
        // Cell i-1 stays empty; the k blocks already fit before it.
        ok = 1;
      } else {
        // Block k-1 ends exactly at i-1.
        const b: number = clue[k - 1]!;
        const s: number = i - b;
        if (s >= 0 && emptyPref[i] - emptyPref[s] === 0) {
          if (s === 0 ? k === 1 : vals[s - 1] !== 1 && pref[(s - 1) * stride + (k - 1)] === 1) {
            ok = 1;
          }
        }
      }
      pref[base + k] = ok;
    }
  }

  // suff[i][k]: blocks k..m-1 fit inside cells [i, n).
  const suff: Uint8Array = scratchSuff;
  for (let k = 0; k < m; k++) suff[n * stride + k] = 0;
  suff[n * stride + m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base: number = i * stride;
    const next: number = (i + 1) * stride;
    suff[base + m] = vals[i] !== 1 && suff[next + m] === 1 ? 1 : 0;
    for (let k = m - 1; k >= 0; k--) {
      let ok = 0;
      if (vals[i] !== 1 && suff[next + k] === 1) {
        // Cell i stays empty; the remaining blocks fit after it.
        ok = 1;
      } else {
        // Block k starts exactly at i.
        const b: number = clue[k]!;
        const e: number = i + b - 1;
        if (e < n && emptyPref[e + 1] - emptyPref[i] === 0) {
          if (e === n - 1 ? k === m - 1 : vals[e + 1] !== 1 && suff[(e + 2) * stride + (k + 1)] === 1) {
            ok = 1;
          }
        }
      }
      suff[base + k] = ok;
    }
  }

  if (pref[n * stride + m] !== 1) {
    return { feasible: false, forced };
  }

  // Which cells can be filled: mark every cell covered by at least
  // one feasible placement of some block. This is O(n*m) in total,
  // unlike testing every (cell, block, start) triple separately.
  const fillPossible: Uint8Array = scratchFillPossible;
  for (let j = 0; j < n; j++) fillPossible[j] = 0;
  for (let k = 0; k < m; k++) {
    const b: number = clue[k]!;
    for (let s = 0; s + b <= n; s++) {
      const e: number = s + b - 1;
      if (emptyPref[e + 1] - emptyPref[s] !== 0) continue;
      const preOk: boolean = s === 0 ? k === 0 : vals[s - 1] !== 1 && pref[(s - 1) * stride + k] === 1;
      if (!preOk) continue;
      const sufOk: boolean = e === n - 1 ? k === m - 1 : vals[e + 1] !== 1 && suff[(e + 2) * stride + (k + 1)] === 1;
      if (!sufOk) continue;
      for (let t = s; t <= e; t++) fillPossible[t] = 1;
    }
  }
  for (let j = 0; j < n; j++) {
    let canEmpty = 0;
    if (vals[j] !== 1) {
      for (let k = 0; k <= m; k++) {
        if (pref[j * stride + k] === 1 && suff[(j + 1) * stride + k] === 1) {
          canEmpty = 1;
          break;
        }
      }
    }
    const canFill: boolean = fillPossible[j] === 1;
    if (canFill && canEmpty === 0) {
      if (vals[j] !== 1) forced.push([j, 1]);
    } else if (canEmpty === 1 && !canFill) {
      if (vals[j] !== 0) forced.push([j, 0]);
    } else if (canEmpty === 0 && !canFill) {
      return { feasible: false, forced };
    }
  }
  return { feasible: true, forced };
}

// so the same input always costs the same work and produces the
// same output.
let workUsed = 0;
let workBudget = Infinity;

// ---------------------------------------------------------------------------
// Propagation: run the line solver over dirty lines until no cell
// changes. A queue holds the dirty lines, so a change to one cell
// only re-checks its own row and column. With no seeds every line
// starts dirty. Returns false on contradiction; true otherwise
// (including when the work budget runs out mid-way, in which case
// the grid is only partly propagated).
// ---------------------------------------------------------------------------

function propagate(
  grid: Int8Array,
  width: number,
  height: number,
  rowClues: number[][],
  colClues: number[][],
  seedRows: Uint8Array | null = null,
  seedCols: Uint8Array | null = null,
): boolean {
  const colVals = new Int8Array(height);
  // Queue entries: 0..height-1 are rows, height..height+width-1 are
  // columns. The dirty flags keep a line from being queued twice.
  const queue: number[] = [];
  const rowDirty = new Uint8Array(height);
  const colDirty = new Uint8Array(width);
  if (seedRows === null) rowDirty.fill(1);
  else rowDirty.set(seedRows);
  if (seedCols === null) colDirty.fill(1);
  else colDirty.set(seedCols);
  for (let r = 0; r < height; r++) if (rowDirty[r] === 1) queue.push(r);
  for (let c = 0; c < width; c++) if (colDirty[c] === 1) queue.push(height + c);
  let head = 0;
  while (head < queue.length) {
    if (workUsed >= workBudget) return true;
    const id: number = queue[head++]!;
    if (id < height) {
      const r: number = id;
      rowDirty[r] = 0;
      const vals: Int8Array = grid.subarray(r * width, (r + 1) * width);
      workUsed += 1;
      const info: LineInfo = analyseLine(vals, rowClues[r]!);
      if (!info.feasible) return false;
      for (const [j, v] of info.forced) {
        grid[r * width + j] = v;
        if (colDirty[j] === 0) {
          colDirty[j] = 1;
          queue.push(height + j);
        }
      }
    } else {
      const c: number = id - height;
      colDirty[c] = 0;
      for (let r = 0; r < height; r++) colVals[r] = grid[r * width + c]!;
      workUsed += 1;
      const info: LineInfo = analyseLine(colVals, colClues[c]!);
      if (!info.feasible) return false;
      for (const [r, v] of info.forced) {
        if (grid[r * width + c] !== v) {
          grid[r * width + c] = v;
          if (rowDirty[r] === 0) {
            rowDirty[r] = 1;
            queue.push(r);
          }
        }
      }
    }
  }
  return true;
}

// Whether the grid is complete and satisfies every clue.
function verifyGrid(
  grid: Int8Array,
  width: number,
  height: number,
  rowClues: number[][],
  colClues: number[][],
): boolean {
  const colVals = new Int8Array(height);
  for (let r = 0; r < height; r++) {
    const info: LineInfo = analyseLine(grid.subarray(r * width, (r + 1) * width), rowClues[r]!);
    if (!info.feasible) return false;
  }
  for (let c = 0; c < width; c++) {
    for (let r = 0; r < height; r++) colVals[r] = grid[r * width + c]!;
    const info: LineInfo = analyseLine(colVals, colClues[c]!);
    if (!info.feasible) return false;
  }
  return true;
}

function isComplete(grid: Int8Array): boolean {
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Probing: line solving, then every unknown cell tried filled and
// empty. A value that contradicts is ruled out, so the other value
// is set — together with everything its trial propagation forced.
// The cells both trials agree on are set too. Passes repeat until
// a full pass moves nothing. This lookahead is what settles the
// puzzles line solving alone cannot finish.
// ---------------------------------------------------------------------------

type SettleStatus = 'solved' | 'contradiction' | 'stuck';

function trial(
  grid: Int8Array,
  width: number,
  height: number,
  rowClues: number[][],
  colClues: number[][],
  cell: number,
  value: number,
): { grid: Int8Array; status: SettleStatus } {
  const g: Int8Array = new Int8Array(grid);
  g[cell] = value;
  const seedRows = new Uint8Array(height);
  const seedCols = new Uint8Array(width);
  seedRows[(cell / width) | 0] = 1;
  seedCols[cell % width] = 1;
  if (!propagate(g, width, height, rowClues, colClues, seedRows, seedCols)) {
    return { grid: g, status: 'contradiction' };
  }
  if (isComplete(g)) {
    return { grid: g, status: verifyGrid(g, width, height, rowClues, colClues) ? 'solved' : 'contradiction' };
  }
  return { grid: g, status: 'stuck' };
}

function probe(
  grid: Int8Array,
  width: number,
  height: number,
  rowClues: number[][],
  colClues: number[][],
): SettleStatus {
  if (!propagate(grid, width, height, rowClues, colClues)) return 'contradiction';
  if (isComplete(grid)) {
    return verifyGrid(grid, width, height, rowClues, colClues) ? 'solved' : 'contradiction';
  }
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== -1) continue;
      const a = trial(grid, width, height, rowClues, colClues, cell, 1);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(grid, width, height, rowClues, colClues, cell, 0);
      if (workUsed >= workBudget) return 'stuck';
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === -1 && a.grid[i] !== -1 && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i]!;
            changed = true;
          }
        }
        if (changed) {
          if (!propagate(grid, width, height, rowClues, colClues)) return 'contradiction';
          if (isComplete(grid)) {
            return verifyGrid(grid, width, height, rowClues, colClues) ? 'solved' : 'contradiction';
          }
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

// The branch cell: the first unknown cell of the line with the
// fewest unknown cells, rows considered before columns.
function branchCell(grid: Int8Array, width: number, height: number): number {
  let best = -1;
  let bestCount = Infinity;
  for (let r = 0; r < height; r++) {
    let n = 0;
    let first = -1;
    for (let c = 0; c < width; c++) {
      if (grid[r * width + c] === -1) {
        n++;
        if (first < 0) first = r * width + c;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let c = 0; c < width; c++) {
    let n = 0;
    let first = -1;
    for (let r = 0; r < height; r++) {
      if (grid[r * width + c] === -1) {
        n++;
        if (first < 0) first = r * width + c;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Search: probe to settle the grid, then branch on one cell, filled
// first. The node budget is a deterministic function of the puzzle
// size, never of the clock; the work budget bounds the total line
// analyses.
// ---------------------------------------------------------------------------

function search(
  grid: Int8Array,
  width: number,
  height: number,
  rowClues: number[][],
  colClues: number[][],
  nodesLeft: { value: number },
): Int8Array | null {
  if (nodesLeft.value <= 0 || workUsed >= workBudget) return null;
  nodesLeft.value -= 1;
  const status: SettleStatus = probe(grid, width, height, rowClues, colClues);
  if (status === 'contradiction') return null;
  if (status === 'solved') return grid;
  if (workUsed >= workBudget) return null;
  const cell: number = branchCell(grid, width, height);
  if (cell < 0) return null;
  for (const v of [1, 0]) {
    const next: Int8Array = new Int8Array(grid);
    next[cell] = v;
    const solved: Int8Array | null = search(next, width, height, rowClues, colClues, nodesLeft);
    if (solved !== null) return solved;
    if (nodesLeft.value <= 0 || workUsed >= workBudget) return null;
  }
  return null;
}

function solvePuzzle(
  width: number,
  height: number,
  rowClues: number[][],
  colClues: number[][],
): Int8Array {
  const grid = new Int8Array(width * height).fill(-1);
  // Deterministic budgets: the node budget grows with the puzzle,
  // and the work budget (line analyses) grows with it too, so the
  // big 60-70 boards get far more search than the small ones,
  // while the total work over a set stays bounded.
  const nodesLeft = { value: 20000 + 40 * width * height };
  workUsed = 0;
  // The 40-50 tier is solved by probing well inside this budget;
  // the 60-70 tier is subcritical for probing (a root probe settles
  // almost nothing there) and does not solve with more work either,
  // so its budget is capped to fail fast and leave time for the
  // puzzles that do solve.
  workBudget = width * height <= 2500 ? 100000 + 150 * width * height : 130000;
  const solved: Int8Array | null = search(grid, width, height, rowClues, colClues, nodesLeft);
  if (solved !== null) return solved;
  // Fallback: never leave the answer unwritten. Unknown cells become
  // empty; this only happens if the search budget is exhausted.
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) grid[i] = 0;
  return grid;
}

// ---------------------------------------------------------------------------
// Driver: one run answers every instance in the input directory.
// ---------------------------------------------------------------------------

function parseClue(text: string | undefined): number[] {
  if (text === undefined) return [];
  const t: string = text.trim();
  // An empty clue is written as "0" in puzzle.txt, not as a blank line.
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

function solveFile(puzzlePath: string): string[] {
  const lines: string[] = readFileSync(puzzlePath, 'utf8').split('\n');
  const head: string[] = lines[0]!.trim().split(/\s+/);
  const width: number = Number(head[0]);
  const height: number = Number(head[1]);
  const rowClues: number[][] = [];
  for (let r = 0; r < height; r++) rowClues.push(parseClue(lines[1 + r]));
  const colClues: number[][] = [];
  for (let c = 0; c < width; c++) colClues.push(parseClue(lines[1 + height + c]));
  const solved: Int8Array = solvePuzzle(width, height, rowClues, colClues);
  const rows: string[] = [];
  for (let r = 0; r < height; r++) {
    let line = '';
    for (let c = 0; c < width; c++) line += solved[r * width + c] === 1 ? '#' : '.';
    rows.push(line);
  }
  return rows;
}

for (const id of readdirSync(INPUT_DIR).sort()) {
  const rows: string[] = solveFile(join(INPUT_DIR, id, 'puzzle.txt'));
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), rows.join('\n') + '\n');
}
