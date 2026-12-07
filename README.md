[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/calonrajaofficial/rubiks-cube-solver/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/calonrajaofficial/rubiks-cube-solver/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

# Rubik's Cube Solver

A fast two-phase Rubik's Cube solver for make.fun's
"Build the best Rubik's Cube solver" bounty ($150, 50 paid places).
One program answers all 10 instances of a set in a single run on Node 22,
with no network and no dependencies — just `main.ts`.

## How it works

My own implementation of Herbert Kociemba's two-phase algorithm, written
from scratch:

- **Phase 1** drives the cube into the subgroup G1 (oriented corners and
  edges, middle-slice edges in the slice) with an IDA* search guided by
  exact pruning tables: a combined corner-twist + edge-flip table
  (2,187 × 2,048 states) and a slice-combination table.
- **Phase 2** finishes inside G1 with a depth-limited DFS over its
  10 moves, guided by exact corner-permutation, edge-permutation and
  slice-permutation tables.
- **Why it beats the house baseline:** the baseline stops at its first
  solution of at most 22 moves. This solver tries up to 250 phase-1
  solutions per depth, probes each with a shallow phase-2 search, keeps
  the shortest total, and falls back to a deep search when no solution
  exists yet. Moves are tried best-first (lowest resulting heuristic),
  which is what makes the search fast enough to afford all that.
- **Deterministic:** every budget is a node count, never the wall clock,
  and no randomness is used — two executions write identical bytes.

## Practice results

On the kit's practice set (10 cubes, par 14–16), scored with the kit's
own scorer:

| instance | moves | points |
|----------|-------|--------|
| i001 | 21 | 664 |
| i002 | 20 | 592 |
| i003 | 22 | 572 |
| i004 | 21 | 556 |
| i005 | 19 | 767 |
| i006 | 22 | 524 |
| i007 | 22 | 623 |
| i008 | 19 | 699 |
| i009 | 20 | 650 |
| i010 | 21 | 608 |

**Total score 625,505** (house baseline two-phase 1.0.0 scores 585,405
on the same set). All 10 instances answered, one run in ~10 s locally
(budget 60 s for the whole set).

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/cube.txt` (or `$MAKEFUN_INPUT_DIR`), writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`) for every
instance: a space-separated move string in the half-turn metric
(`U`, `U2`, `U'`, ...).
