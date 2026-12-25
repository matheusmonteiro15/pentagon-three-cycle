module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Cubic Triangle-Free Graphs Are 3-Colourable (Brooks' Theorem for Girth $\ge 4$)

This module states `PentagonProblem.pentagon_problem.variants.three_cycle` verbatim from
`FormalConjectures/Other/PentagonProblem.lean` in `google-deepmind/formal-conjectures`
(commit `f1a3c195f344443d9086d175f44f3ae9a57587d2`).

*References:*
- R. L. Brooks, *On colouring the nodes of a network*, Math. Proc. Cambridge Philos. Soc.
  **37** (1941), 194–197.
- L. Lovász, *Three short proofs in graph theory*, J. Combin. Theory Ser. B **19** (1975),
  269–271.
- J. Nešetřil, *Aspects of structural combinatorics (graph homomorphisms and their use)*,
  Taiwanese J. Math. **3** (1999), 381–423.
-/

@[expose] public section

open SimpleGraph

namespace PentagonProblem

/-- By Brooks' theorem, every cubic graph of girth at least $4$ is $3$-colourable, that is, it
has a homomorphism to $C_3 = K_3$. -/
theorem pentagon_problem.variants.three_cycle (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hg : 4 ≤ G.egirth) :
    Nonempty (G →g cycleGraph 3) := by
  sorry

end PentagonProblem
