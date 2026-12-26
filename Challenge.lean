module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Brooks' Theorem and Sharp Odd-Cycle Homomorphism Thresholds

This module states eight theorems in graph colouring and sparse graph homomorphisms using only
standard Mathlib definitions (no custom definitions):

1. `PentagonProblem.brooks_theorem` — Brooks' theorem for connected non-complete graphs with
   $\Delta(G) \ge 3$.
2. `PentagonProblem.brooks_theorem_complete` — Complete Brooks' theorem across all degrees:
   every finite connected graph that is neither complete nor isomorphic to an odd cycle is
   $\Delta(G)$-colourable.
3. `PentagonProblem.brooks_theorem_cliqueFree` — Clique-free Brooks' theorem for arbitrary
   (possibly disconnected) finite graphs with $\Delta \le k$ ($k \ge 3$) and no $(k + 1)$-clique.
4. `PentagonProblem.pentagon_problem.variants.three_cycle` — Verbatim statement from
   `FormalConjectures/Other/PentagonProblem.lean` in `google-deepmind/formal-conjectures`
   (commit `f1a3c195f344443d9086d175f44f3ae9a57587d2`).
5. `PentagonProblem.hom_odd_cycle_of_mad_lt` — General odd-cycle homomorphism theorem: for all
   $k \ge 1$, every finite graph of odd girth at least $2k + 1$ and maximum average degree
   strictly less than $(4k - 1)/(2k - 1)$ admits a homomorphism to $C_{2k+1}$.
6. `PentagonProblem.hom_C5_of_mad_lt_twelve_fifths` — Sharp $C_5$-homomorphism theorem of
   Borodin, Hartke, Ivanova, Kostochka, and West (2008): every finite triangle-free graph with
   maximum average degree strictly less than $12/5$ admits a homomorphism to $C_5$.
7. `PentagonProblem.twelve_fifths_sharp` — Exact sharpness of the $12/5$ threshold: there exists
   a subcubic triangle-free graph on $10$ vertices with girth at least $5$, exact maximum average
   degree $12/5$, and no homomorphism to $C_5$.
8. `PentagonProblem.odd_cycle_mad_barrier` — General odd-cycle sharpness barrier: for every
   $k \ge 1$, there exists a subcubic graph on $6k - 2$ vertices with girth at least $2k + 1$,
   exact maximum average degree $6k/(3k - 1)$, and no homomorphism to $C_{2k+1}$.

*References:*
- R. L. Brooks, *On colouring the nodes of a network*, Math. Proc. Cambridge Philos. Soc.
  **37** (1941), 194–197.
- L. Lovász, *Three short proofs in graph theory*, J. Combin. Theory Ser. B **19** (1975),
  269–271.
- J. Nešetřil, *Aspects of structural combinatorics (graph homomorphisms and their use)*,
  Taiwanese J. Math. **3** (1999), 381–423.
- O. V. Borodin, S. G. Hartke, A. O. Ivanova, A. V. Kostochka, and D. B. West, *Circular
  $(5, 2)$-coloring of sparse graphs*, Sib. Èlektron. Mat. Izv. **5** (2008), 417–426.
- Z. Dvořák and L. Postle, *Density of $5/2$-critical graphs*, Combinatorica **37** (2017),
  863–886.
-/

@[expose] public section

open SimpleGraph

namespace PentagonProblem

/-- **Brooks' Theorem ($\Delta \ge 3$):** Every finite connected non-complete simple graph $G$
with maximum degree $\Delta(G) \ge 3$ is $\Delta(G)$-colourable. -/
theorem brooks_theorem {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree) (hnc : G ≠ ⊤) :
    G.Colorable G.maxDegree := by
  sorry

/-- **Complete Brooks' Theorem:** Every finite connected simple graph $G$ that is neither complete
nor isomorphic to an odd cycle is $\Delta(G)$-colourable. -/
theorem brooks_theorem_complete {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hnc : G ≠ ⊤)
    (hnotodd : ∀ m : ℕ, Odd m → IsEmpty (G ≃g cycleGraph m)) :
    G.Colorable G.maxDegree := by
  sorry

/-- **Brooks' Theorem (clique-free form):** For every $k \ge 3$, every finite simple graph with
maximum degree at most $k$ and no $(k + 1)$-clique is $k$-colourable. -/
theorem brooks_theorem_cliqueFree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclique : G.CliqueFree (k + 1)) :
    G.Colorable k := by
  sorry

/-- By Brooks' theorem, every cubic graph of girth at least $4$ is $3$-colourable, that is, it
has a homomorphism to $C_3 = K_3$. -/
theorem pentagon_problem.variants.three_cycle (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hg : 4 ≤ G.egirth) :
    Nonempty (G →g cycleGraph 3) := by
  sorry

/-- **General Odd-Cycle Sparse Homomorphism Theorem:** For every $k \ge 1$, every finite simple
graph $G$ with odd girth at least $2k + 1$ and maximum average degree strictly less than
$(4k - 1) / (2k - 1)$ admits a graph homomorphism to $C_{2k+1}$. -/
theorem hom_odd_cycle_of_mad_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hodd : ∀ {v : V} (c : G.Walk v v), c.IsCycle → Odd c.length → 2 * k + 1 ≤ c.length)
    (hmad : ∀ S : Finset V, S.Nonempty →
      (2 * k - 1) * (2 * (G.induce (S : Set V)).edgeFinset.card) < (4 * k - 1) * S.card) :
    Nonempty (G →g cycleGraph (2 * k + 1)) := by
  sorry

/-- **Borodin–Hartke–Ivanova–Kostochka–West Theorem (2008):** Every finite triangle-free graph
with maximum average degree strictly less than $12/5$ admits a graph homomorphism to $C_5$. -/
theorem hom_C5_of_mad_lt_twelve_fifths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hmad : ∀ S : Finset V, S.Nonempty →
      5 * (G.induce (S : Set V)).edgeFinset.card < 6 * S.card) :
    Nonempty (G →g cycleGraph 5) := by
  sorry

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
      IsEmpty (G →g cycleGraph 5) := by
  sorry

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
      IsEmpty (G →g cycleGraph (2 * k + 1)) := by
  sorry

end Sharpness

end PentagonProblem
