module

public import PentagonThreeCycle

/-!
# Proved Solutions for `Challenge.lean`

Connects all eight theorem declarations in `Challenge.lean` to their complete, sorry-free Lean 4 /
Mathlib proofs in `PentagonThreeCycle`.
-/

@[expose] public section

open SimpleGraph

namespace PentagonProblem

/-- **Brooks' Theorem ($\Delta \ge 3$):** Every finite connected non-complete simple graph $G$
with maximum degree $\Delta(G) \ge 3$ is $\Delta(G)$-colourable. -/
theorem brooks_theorem {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree) (hnc : G ≠ ⊤) :
    G.Colorable G.maxDegree :=
  PentagonThreeCycle.brooks_theorem_proof G hconn hΔ hnc

/-- **Complete Brooks' Theorem:** Every finite connected simple graph $G$ that is neither complete
nor isomorphic to an odd cycle is $\Delta(G)$-colourable. -/
theorem brooks_theorem_complete {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hnc : G ≠ ⊤)
    (hnotodd : ∀ m : ℕ, Odd m → IsEmpty (G ≃g cycleGraph m)) :
    G.Colorable G.maxDegree :=
  PentagonThreeCycle.brooks_theorem_complete_proof G hconn hnc hnotodd

/-- **Brooks' Theorem (clique-free form):** For every $k \ge 3$, every finite simple graph with
maximum degree at most $k$ and no $(k + 1)$-clique is $k$-colourable. -/
theorem brooks_theorem_cliqueFree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclique : G.CliqueFree (k + 1)) :
    G.Colorable k :=
  PentagonThreeCycle.brooks_theorem_cliqueFree_proof G hk hdeg hclique

/-- By Brooks' theorem, every cubic graph of girth at least $4$ is $3$-colourable, that is, it
has a homomorphism to $C_3 = K_3$. -/
theorem pentagon_problem.variants.three_cycle (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hg : 4 ≤ G.egirth) :
    Nonempty (G →g cycleGraph 3) :=
  PentagonThreeCycle.three_cycle_proof V G hG hg

/-- **General Odd-Cycle Sparse Homomorphism Theorem:** For every $k \ge 1$, every finite simple
graph $G$ with odd girth at least $2k + 1$ and maximum average degree strictly less than
$(4k - 1) / (2k - 1)$ admits a graph homomorphism to $C_{2k+1}$. -/
theorem hom_odd_cycle_of_mad_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hodd : ∀ {v : V} (c : G.Walk v v), c.IsCycle → Odd c.length → 2 * k + 1 ≤ c.length)
    (hmad : ∀ S : Finset V, S.Nonempty →
      (2 * k - 1) * (2 * (G.induce (S : Set V)).edgeFinset.card) < (4 * k - 1) * S.card) :
    Nonempty (G →g cycleGraph (2 * k + 1)) :=
  PentagonThreeCycle.hom_odd_cycle_of_mad_lt_proof G hk hodd hmad

/-- **Borodin–Hartke–Ivanova–Kostochka–West Theorem (2008):** Every finite triangle-free graph
with maximum average degree strictly less than $12/5$ admits a graph homomorphism to $C_5$. -/
theorem hom_C5_of_mad_lt_twelve_fifths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hmad : ∀ S : Finset V, S.Nonempty →
      5 * (G.induce (S : Set V)).edgeFinset.card < 6 * S.card) :
    Nonempty (G →g cycleGraph 5) :=
  PentagonThreeCycle.hom_C5_of_mad_lt_twelve_fifths_proof G htri hmad

section Sharpness

open scoped Classical

/-- **Exact Sharpness of the $12/5$ Threshold for $C_5$-Homomorphisms:** There exists a subcubic
triangle-free graph on $10$ vertices with girth at least $5$, exact maximum average degree $12/5$,
and no homomorphism to $C_5$. -/
theorem twelve_fifths_sharp :
    ∃ G : SimpleGraph (Fin 10),
      G.CliqueFree 3 ∧
      (5 : ℕ∞) ≤ G.egirth ∧
      (∀ v, G.degree v ≤ 3) ∧
      (∀ S : Finset (Fin 10), S.Nonempty →
        5 * (G.induce (S : Set (Fin 10))).edgeFinset.card ≤ 6 * S.card) ∧
      5 * G.edgeFinset.card = 6 * Fintype.card (Fin 10) ∧
      IsEmpty (G →g cycleGraph 5) :=
  PentagonThreeCycle.twelve_fifths_sharp_proof

/-- **General Odd-Cycle MAD Barrier:** For every $k \ge 1$, there exists a subcubic graph on
$6k - 2$ vertices with girth at least $2k + 1$, exact maximum average degree $6k / (3k - 1)$, and
no homomorphism to $C_{2k+1}$. -/
theorem odd_cycle_mad_barrier (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (6 * k - 2)),
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth ∧
      (∀ v, G.degree v ≤ 3) ∧
      (∀ S : Finset (Fin (6 * k - 2)), S.Nonempty →
        (3 * k - 1) * (G.induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card ≤ 3 * k * S.card) ∧
      (3 * k - 1) * G.edgeFinset.card = 3 * k * Fintype.card (Fin (6 * k - 2)) ∧
      IsEmpty (G →g cycleGraph (2 * k + 1)) :=
  PentagonThreeCycle.odd_cycle_mad_barrier_proof k hk

end Sharpness

end PentagonProblem
