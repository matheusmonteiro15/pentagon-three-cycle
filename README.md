# Cubic Triangle-Free Graphs Are 3-Colourable in Lean 4

[![CI](https://github.com/matheusmonteiro15/pentagon-three-cycle/actions/workflows/ci.yml/badge.svg)](https://github.com/matheusmonteiro15/pentagon-three-cycle/actions/workflows/ci.yml)

A standalone Lean 4 / Mathlib formalization proving that every finite cubic graph of girth at least $4$ admits a homomorphism to $C_3$, matching `PentagonProblem.pentagon_problem.variants.three_cycle` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/PentagonProblem.lean).

## Mathematical statement

By Brooks' theorem, every finite $3$-regular graph $G$ with girth at least $4$ (in particular, triangle-free) is $3$-colourable, i.e., admits a graph homomorphism $G \to C_3 = K_3$:

```lean
theorem pentagon_problem.variants.three_cycle (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hg : 4 ≤ G.egirth) :
    Nonempty (G →g cycleGraph 3)
```

### Proof overview

1. Since `cycleGraph 3 = ⊤`, a homomorphism `G →g cycleGraph 3` is a proper $3$-colouring; girth $\ge 4$ implies $G$ is triangle-free, and the problem reduces to each connected component.
2. **Greedy extension (`PentagonThreeCycle.greedy_extend`):** In a finite graph with $\Delta \le 3$, any proper $3$-colouring outside a connected vertex set $U \ni r$ extends to all vertices except $r$ by repeatedly colouring and deleting a vertex of maximum distance from $r$ in $U$.
3. **Cut-vertex gluing & Lovász triples (`PentagonThreeCycle.colorable_connected_cubic_triangle_free`):**
   - If a connected cubic triangle-free graph $H$ has a cut vertex $w$, each component of $H - w$ together with $w$ has $\deg(w) \le 2$, is $3$-colourable by greedy extension, and glues across $w$ after translating colours so $c(w) = 0$.
   - Otherwise $H$ is $2$-connected. Fixing $u \in V(H)$, either $H - u$ is $2$-connected (giving a Lovász triple $(v_0, u, z)$ for $u \sim v_0 \sim z$) or $H - u$ has a cut vertex, in which case minimal separating pieces $(c_1, C_1)$ and $(c_2, C_2)$ yield non-adjacent neighbours $x \in C_1, y \in C_2$ of $u$ with $H - \{x, y\}$ connected, giving a Lovász triple $(u, x, y)$.

## Repository layout (Palomar format)

- [`Challenge.lean`](Challenge.lean) — small, human-auditable statement-only surface with the verbatim theorem statement from `formal-conjectures`.
- [`PentagonThreeCycle/Basic.lean`](PentagonThreeCycle/Basic.lean) — complete sorry-free proof of Brooks' theorem for cubic triangle-free graphs (`colorable_connected_cubic_triangle_free` and `three_cycle_proof`).
- [`Solution.lean`](Solution.lean) — connects `PentagonProblem.pentagon_problem.variants.three_cycle` to the proof.
- [`comparator.json`](comparator.json) — configuration for `lake comparator` checking `Solution` against `Challenge`.
- [`formalization.yaml`](formalization.yaml) — Palomar `v0.4` metadata.

## Local verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

This repository is packaged for submission to the Palomar Registry via https://submit.palomar-registry.org/.
