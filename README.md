# Brooks' Theorem and Sharp Odd-Cycle Homomorphism Thresholds in Lean 4

[![CI](https://github.com/matheusmonteiro15/pentagon-three-cycle/actions/workflows/ci.yml/badge.svg)](https://github.com/matheusmonteiro15/pentagon-three-cycle/actions/workflows/ci.yml)

A standalone Lean 4 / Mathlib formalization proving **Brooks' theorem** in full generality, a **general odd-cycle homomorphism theorem** for sparse graphs of high odd girth, the **sharp Borodin–Hartke–Ivanova–Kostochka–West (2008) theorem** ($\mathrm{mad}(G) < \frac{12}{5}$ and triangle-free $\implies G \to C_5$), and an **exact unified sharpness barrier family** (including the famous 10-vertex subcubic girth-5 barrier $E_1$ at $\mathrm{mad} = \frac{12}{5}$).

The repository also preserves `PentagonProblem.pentagon_problem.variants.three_cycle` verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/PentagonProblem.lean).

## Main theorems (`Challenge.lean`)

All eight statements use only standard Mathlib definitions (zero custom definitions in `Challenge.lean`):

1. **`PentagonProblem.brooks_theorem`** — Every finite connected non-complete graph $G$ with $\Delta(G) \ge 3$ is $\Delta(G)$-colourable.
2. **`PentagonProblem.brooks_theorem_complete`** — Complete Brooks' theorem across all degrees $\Delta \ge 0$: every finite connected graph that is neither complete nor isomorphic to an odd cycle is $\Delta(G)$-colourable.
3. **`PentagonProblem.brooks_theorem_cliqueFree`** — For all $k \ge 3$, every finite graph with $\Delta(G) \le k$ and no $(k + 1)$-clique is $k$-colourable.
4. **`PentagonProblem.pentagon_problem.variants.three_cycle`** — Verbatim `formal-conjectures` statement: every finite cubic graph of girth at least $4$ admits a homomorphism to $C_3$.
5. **`PentagonProblem.hom_odd_cycle_of_mad_lt`** — For all $k \ge 1$, every finite graph with odd girth at least $2k + 1$ and $\mathrm{mad}(G) < \frac{4k - 1}{2k - 1}$ admits a homomorphism to $C_{2k + 1}$.
6. **`PentagonProblem.hom_C5_of_mad_lt_twelve_fifths`** — **Borodin–Hartke–Ivanova–Kostochka–West (2008):** every finite triangle-free graph with $\mathrm{mad}(G) < \frac{12}{5}$ (stated in integer form `5 * e(G[S]) < 6 * |S|` for every nonempty $S$) admits a homomorphism to $C_5$.
7. **`PentagonProblem.twelve_fifths_sharp`** — **Sharpness of $12/5$:** there exists a subcubic triangle-free graph on $10$ vertices with girth $\ge 5$, exact $\mathrm{mad} = \frac{12}{5}$ ($12$ edges), and no homomorphism to $C_5$.
8. **`PentagonProblem.odd_cycle_mad_barrier`** — **General odd-cycle sharpness barrier:** for every $k \ge 1$, there exists a subcubic graph on $6k - 2$ vertices with girth $\ge 2k + 1$, exact $\mathrm{mad} = \frac{6k}{3k - 1}$, and no homomorphism to $C_{2k + 1}$.

## Proof architecture

- [`PentagonThreeCycle/Brooks.lean`](PentagonThreeCycle/Brooks.lean) — Full Brooks' theorem via Lovász's (1975) greedy distance-based extension, cut-vertex gluing, minimal separating pieces in $2$-connected $k$-regular graphs, and the structural classification `G ≃g cycleGraph (Fintype.card V)` for finite connected $2$-regular graphs.
- [`PentagonThreeCycle/Threads.lean`](PentagonThreeCycle/Threads.lean) — Walk-length reachability in $C_{2k+1}$, maximal degree-$2$ thread decomposition (`tLen`, `otherEnd`, `otherPrev`, `threadInternals`), the exact counting identity $2|V_2| = \sum_{(u, y)} \mathrm{tLen}(u, y)$, and the general thread-gluing extension lemma `extend_hom_delSet`.
- [`PentagonThreeCycle/OddCycleMad.lean`](PentagonThreeCycle/OddCycleMad.lean) — General odd-cycle theorem `hom_odd_cycle_of_mad_lt_proof` via strong induction on induced subgraphs, loop-thread contraction, and vertex-level thread-length bounds.
- [`PentagonThreeCycle/HomC5Fin5.lean`](PentagonThreeCycle/HomC5Fin5.lean) — Exhaustively verified `Fin 5` combinatorics, cycle non-adjacency list colouring (`cycle_nonAdj_colorable`), the `StrongRow` / `StrongPath` transfer-matrix calculus, and universal 1-, 2-, and 3-exit hub solvability lemmas.
- [`PentagonThreeCycle/HomC5Trees.lean`](PentagonThreeCycle/HomC5Trees.lean) — Minimal triangle-free counterexample `MinC5`, Type-B subgraph $\mathcal{B}$, acyclicity (Claim B1), uniqueness of $(2, 1, 1)$-roots per component (Claim B2), tree dart counting, and the 1-exit active tree extension theorem (`activeTree_one_exit`).
- [`PentagonThreeCycle/HomC5MultiExit.lean`](PentagonThreeCycle/HomC5MultiExit.lean) — Reusable `subBranch` recursion and the 2-exit and 3-exit active tree extension theorems (`activeTree_two_exits`, `activeTree_three_exits`).
- [`PentagonThreeCycle/HomC5Hubs.lean`](PentagonThreeCycle/HomC5Hubs.lean), [`PentagonThreeCycle/HomC5H3.lean`](PentagonThreeCycle/HomC5H3.lean), [`PentagonThreeCycle/HomC5H5.lean`](PentagonThreeCycle/HomC5H5.lean) — Complete proofs of all six forbidden hub configurations H1–H6.
- [`PentagonThreeCycle/HomC5.lean`](PentagonThreeCycle/HomC5.lean) — Global discharging in integer tenths (target `24`), payment conservation, active-tree and non-active vertex bounds, and the strong-induction proof of `hom_C5_of_mad_lt_twelve_fifths_proof`.
- [`PentagonThreeCycle/Sharpness.lean`](PentagonThreeCycle/Sharpness.lean) — Unified subdivided-$K_4$ barrier family `barrierGraph k hk` on `Fin (6 * k - 2)` with exact integer fractional orientation, girth $\ge 2k + 1$, and non-homomorphism to $C_{2k+1}$, yielding both `odd_cycle_mad_barrier_proof` and `twelve_fifths_sharp_proof` ($E_1$ at $k = 2$).

## Local verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake --wfail build PentagonThreeCycle Solution
lake build
./scripts/verify-comparator.sh
```

This repository is packaged for submission to the Palomar Registry via https://submit.palomar-registry.org/.
