module

public import PentagonThreeCycle

/-!
# Proved solution for `PentagonProblem.pentagon_problem.variants.three_cycle`

Connects `PentagonProblem.pentagon_problem.variants.three_cycle` from `Challenge.lean` to the
complete sorry-free proof in `PentagonThreeCycle.Basic`.
-/

@[expose] public section

open SimpleGraph

namespace PentagonProblem

/-- By Brooks' theorem, every cubic graph of girth at least $4$ is $3$-colourable, that is, it
has a homomorphism to $C_3 = K_3$. -/
theorem pentagon_problem.variants.three_cycle (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hg : 4 ≤ G.egirth) :
    Nonempty (G →g cycleGraph 3) :=
  PentagonThreeCycle.three_cycle_proof V G hG hg

end PentagonProblem
