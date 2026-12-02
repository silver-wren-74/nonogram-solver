[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/silver-wren-74/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/silver-wren-74/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver

A nonogram (paint-by-numbers) solver for the make.fun competition
`nonogram-solver-01-run-20261202`: one program, `main.ts`, answers all 10
instances of a set in a single run (Node 22, no dependencies, no network,
deterministic — two executions write identical bytes).

## How it works

1. **Exact line solving.** For every row and column, a forward/backward
   dynamic program over the clue's blocks computes the cells every
   placement consistent with the known cells agrees on.
2. **Propagation to a fixed point** over dirty rows and columns.
3. **Probing.** Every unknown cell is tried both ways; a value that
   contradicts is ruled out, and cells both trials agree on are set.
   (Probing runs at the root and while few cells are unknown, where it
   pays; on the 44×43 practice puzzle it collapses 1,874 unknowns to 26.)
4. **Belief-guided search.** Per-cell marginals from the row and column
   placement distributions (counting DP, combined as independent
   estimates) pick the most certain unknown cell to branch on, likeliest
   value first; a line with very few placements is branched over all of
   its placements instead. All work is budgeted in counted DP operations,
   never by the wall clock, so the run is deterministic.

## Practice score

Verified with the kit's own scorer on the practice set:

| instance | size | result |
|----------|------|--------|
| i001–i004 | 22×17 – 30×24 | solved |
| i005 | 44×43 | solved |
| i006 | 49×40 | solved |
| i007–i010 | 60×67 – 65×69 | not solved within budget |

Practice score: **600,000 / 1,000,000** (6 of 10), whole set in ~14 s
of the 60 s wall budget. Every instance is always answered in the
stated format, so the entry passes the format gate.

## Run it

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`), writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`): one line per row,
`#` filled, `.` empty.

## License

MIT — see [LICENSE](LICENSE).
