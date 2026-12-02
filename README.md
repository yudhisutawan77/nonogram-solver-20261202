# Nonogram Solver — make.fun entry

![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/yudhisutawan77/nonogram-solver-20261202/rank.svg)
![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/yudhisutawan77/nonogram-solver-20261202/reward.svg)

Entry for the [nonogram-solver-01-run-20261202 competition](https://make.fun/competitions/nonogram-solver-01-run-20261202): a single-file nonogram solver (`main.ts`, Node 22 erasable TypeScript, no dependencies, no network) that answers all 10 instances of a set in one run.

## Strategy

1. **Line solver** — forward/backward boolean DP over each row/column clue marks cells that are filled or empty in every consistent placement, and reports contradictions.
2. **Propagation** — a queue of dirty lines re-checks only the row and column of a changed cell, iterating to a fixpoint.
3. **Full probing** — every unknown cell is tried filled and empty (seeded propagation from that cell only). A value that contradicts is ruled out; cells both trials agree on are kept. Passes repeat until nothing moves.
4. **Backtracking search** — after probing, branch on the first unknown cell of the most constrained line, filled first, with a deterministic work budget (line analyses + nodes) sized by puzzle area — never the wall clock.

Work budgets are deterministic and size-based, so the same input always produces byte-identical output across runs.

## Practice results (kit practice set, drand round 34439915)

- **6/10 solved** in **13.7 s total** (limit 60 s): i001–i006 solved, i007–i010 (the 60–70 tier) not solved within the work budget — the solver writes a fallback grid for those.
- Baseline line-guess 1.0.0 scores 2/10 on the same set, so this entry is 3× the baseline.
- Determinism verified: two runs produce byte-identical outputs.

## Run

```sh
node main.ts
```

Reads `MAKEFUN_INPUT_DIR` (default `/input`) and writes `MAKEFUN_OUTPUT_DIR` (default `/output`), creating `/output/<id>/solution.txt` per instance (`#` filled, `.` empty).
