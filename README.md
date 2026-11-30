# Cube Cracker

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/sukamtiindrawati-dot/rubiks-cube-solver-01-run-20261129/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/sukamtiindrawati-dot/rubiks-cube-solver-01-run-20261129/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)

A Rubik's Cube solver for [rubiks-cube-solver-01-run-20261129](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129): one program answers 10 scrambled 3x3x3 cubes in a single run, with the shortest solutions it can find. Written from scratch in TypeScript (Node 22, no dependencies, no network).

## How it works

Herbert Kociemba's two-phase algorithm, implemented here in my own code:

- **Phase 1** drives the cube into the subgroup G1 (corners and edges oriented, middle-slice edges in the middle slice) with an IDA* search over twist / flip / slice coordinates, plus combined twist+slice and flip+slice pruning tables.
- **Phase 2** finishes the cube inside G1 (only U/D quarter turns and R/L/F/B half turns) with a second IDA* over corner-permutation / U-D-edge-permutation / slice-permutation coordinates, plus combined pruning tables.
- All pruning tables are built at start-up by breadth-first search from the solved state.
- The solver seeds with a loose 22-move cap (cheap), then descends one length at a time (21, 20, 19, …), stopping at the first length it cannot find — successes are cheap, failed searches are expensive, so it never wastes its budget on doomed short lengths first.

The search is cut off by a fixed **node budget, never by the wall clock**, so two runs write byte-identical answers. It reads only `/input` (or `MAKEFUN_INPUT_DIR`) and writes only `/output` (or `MAKEFUN_OUTPUT_DIR`).

## Local test (practice set)

```
node main.ts   # with MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out
```

Practice-set score **662,198** (10/10 answered, all solutions verified by the kit checker), against the house baseline two-phase 1.0.0 at **564,967**. Solution lengths on the practice set: 16, 20, 20, 21, 19, 20, 20, 19, 20, 20 moves. Two consecutive runs produce byte-identical output.

## Layout

- `main.ts` — the whole solver (cube model, coordinates, pruning tables, search, I/O)
- `LICENSE` — MIT
