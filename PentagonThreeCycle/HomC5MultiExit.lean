module

public import PentagonThreeCycle.HomC5Trees

/-!
# Multi-Exit Active Type-B Tree Extension Theorems

Extends `PentagonThreeCycle.HomC5Trees` from single-exit to two-exit and three-exit active
Type-B trees:

- `exists_two_exits_111_subtree`: Any connected `(1, 1, 1)`-subtree with parent dart `(u₀, y₀)`
  and two distinct leaving exit darts `(u₁, y₁) ≠ (u₂, y₂)` compresses to three `StrongPath`
  transfer matrices `M0, M1, M2` (with `M0` propagating from the parent to the LCA split vertex).
- `activeTree_two_exits`: Any active Type-B tree `T = compB G hM r` with two distinct exit darts
  either splits at `r` (giving `StrongPath M1, M2` from `c r`) or splits inside one branch of `r`
  (giving hanging colour `x_r` and `StrongPath M0, M1, M2`).
- `exists_three_exits_111_subtree` and `activeTree_three_exits`: Same decomposition for three
  distinct exit darts `e₁, e₂, e₃` (two targeting `w` and one targeting `v`, yielding Topo 1 or
  Topo 2 for Hub Reduction H5 when `T₁ = T₃`).
-/

@[expose] public section

open SimpleGraph
open scoped Classical

namespace PentagonThreeCycle

/-! ### Reusable binary-split helpers for `(1, 1, 1)`-subtrees and `(2, 1, 1)`-roots -/

/-- Branch of `S \ {u₀}` reachable in `graphB G hM` from `otherEnd G u₀ y` (empty if `otherEnd ∉ S`). -/
noncomputable def subBranch {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) (S : Finset V) (u₀ y : V) : Finset V :=
  if otherEnd G u₀ y ∈ S then
    (S.erase u₀).filter (ReachInB G hM (S.erase u₀) (otherEnd G u₀ y))
  else ∅

lemma subBranch_subset_erase {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) (S : Finset V) (u₀ y : V) :
    subBranch G hM S u₀ y ⊆ S.erase u₀ := by
  intro x hx
  unfold subBranch at hx
  split_ifs at hx
  · exact (Finset.mem_filter.mp hx).1
  · simp at hx

lemma subBranch_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) (S : Finset V) (u₀ y : V) :
    subBranch G hM S u₀ y ⊆ S := fun _x hx =>
  (Finset.mem_erase.mp (subBranch_subset_erase hM S u₀ y hx)).2

lemma not_mem_subBranch_self {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) (S : Finset V) (u₀ y : V) :
    u₀ ∉ subBranch G hM S u₀ y := fun h =>
  (Finset.mem_erase.mp (subBranch_subset_erase hM S u₀ y h)).1 rfl

lemma subBranch_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} {u₀ : V}
    (hu₀ : u₀ ∈ S) (y : V) : (subBranch G hM S u₀ y).card < S.card := by
  calc (subBranch G hM S u₀ y).card ≤ (S.erase u₀).card :=
        Finset.card_le_card (subBranch_subset_erase hM S u₀ y)
    _ = S.card - 1 := Finset.card_erase_of_mem hu₀
    _ < S.card := by have := Finset.card_pos.mpr ⟨u₀, hu₀⟩; omega

lemma subBranch_eq_empty_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} {u₀ y : V}
    (hout : otherEnd G u₀ y ∉ S) : subBranch G hM S u₀ y = ∅ := by
  simp only [subBranch, hout, ↓reduceIte]

lemma mem_subBranch_of_otherEnd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} {u₀ y : V}
    (hu₀V3 : u₀ ∈ V3 G) (hy : G.Adj u₀ y) (hin : otherEnd G u₀ y ∈ S) :
    otherEnd G u₀ y ∈ subBranch G hM S u₀ y := by
  simp only [subBranch, hin, ↓reduceIte]
  have hne := hM.no_loop_thread hu₀V3 hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hin⟩,
    reachInB_refl hM (Finset.mem_erase.mpr ⟨hne, hin⟩)⟩

lemma subBranch_conn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} {u₀ y : V}
    (hin : otherEnd G u₀ y ∈ S) :
    ∀ v ∈ subBranch G hM S u₀ y, ReachInB G hM (subBranch G hM S u₀ y) (otherEnd G u₀ y) v := by
  intro v hv
  have hv' := hv
  simp only [subBranch, hin, ↓reduceIte] at hv'
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hv').2
  refine ⟨p, fun z hz => ?_⟩
  simp only [subBranch, hin, ↓reduceIte]
  exact Finset.mem_filter.mpr ⟨hp z hz,
    ⟨p.takeUntil z hz, fun t ht => hp t (walk_mem_support_takeUntil p hz ht)⟩⟩

lemma subBranch_stay {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} (hSVB : S ⊆ VB G)
    {u₀ y v z : V} (hv : v ∈ subBranch G hM S u₀ y) (hvz : G.Adj v z) (hzt1 : tLen G v z = 1)
    (hzS : otherEnd G v z ∈ S) (hneu0 : otherEnd G v z ≠ u₀) :
    otherEnd G v z ∈ subBranch G hM S u₀ y := by
  unfold subBranch at hv ⊢
  split_ifs at hv ⊢ with hin
  · obtain ⟨hv_er, hv_r⟩ := Finset.mem_filter.mp hv
    have hz_er : otherEnd G v z ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨hneu0, hzS⟩
    have hadj : (graphB G hM).Adj v (otherEnd G v z) :=
      (graphB_adj_iff hM).mpr ⟨hSVB (Finset.mem_erase.mp hv_er).2, hSVB hzS, z, hvz, hzt1, rfl⟩
    exact Finset.mem_filter.mpr ⟨hz_er, reachInB_trans hM hv_r ⟨Walk.cons hadj Walk.nil, fun t ht => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at ht
      rcases ht with h | h | h
      · rw [h]; exact hv_er
      · rw [h]; exact hz_er
      · simp at h⟩⟩
  · simp at hv

lemma subBranch_uniq_parent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} (hSVB : S ⊆ VB G)
    {u₀ y : V} (hu₀ : u₀ ∈ S) (hy : G.Adj u₀ y) (hyt1 : tLen G u₀ y = 1)
    {v z : V} (hv : v ∈ subBranch G hM S u₀ y) (hvz : G.Adj v z) (hzt1 : tLen G v z = 1)
    (hzu : otherEnd G v z = u₀) : v = otherEnd G u₀ y ∧ z = otherPrev G u₀ y := by
  have hin : otherEnd G u₀ y ∈ S := by
    by_contra hnot; rw [subBranch_eq_empty_of_notMem hM hnot] at hv; simp at hv
  have hv_er := subBranch_subset_erase hM S u₀ y hv
  have hvS : v ∈ S := (Finset.mem_erase.mp hv_er).2
  have hvw : v = otherEnd G u₀ y := by
    by_contra hne
    have hadj_vu : (graphB G hM).Adj u₀ v :=
      ((graphB_adj_iff hM).mpr ⟨hSVB hvS, hSVB hu₀, z, hvz, hzt1, hzu⟩).symm
    have hadj_wu : (graphB G hM).Adj u₀ (otherEnd G u₀ y) :=
      (graphB_adj_iff hM).mpr ⟨hSVB hu₀, hSVB hin, y, hy, hyt1, rfl⟩
    have hd := reachInB_branches_disjoint (S := S) hM hadj_wu hadj_vu (Ne.symm hne)
    have hv_f : v ∈ (S.erase u₀).filter (ReachInB G hM (S.erase u₀) (otherEnd G u₀ y)) := by
      simpa only [subBranch, hin, ↓reduceIte] using hv
    exact Finset.disjoint_left.mp hd hv_f (Finset.mem_filter.mpr ⟨hv_er, reachInB_refl hM hv_er⟩)
  refine ⟨hvw, ?_⟩
  have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB hu₀))) hy
  have hp_adj : G.Adj (otherEnd G u₀ y) (otherPrev G u₀ y) := otherDart_adj G hy
  have hp_t : tLen G (otherEnd G u₀ y) (otherPrev G u₀ y) = 1 := by
    rw [tLen_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB hu₀))) hy, hyt1]
  have hp_end : otherEnd G (otherEnd G u₀ y) (otherPrev G u₀ y) = u₀ := congrArg Prod.fst ho
  by_contra hne_z
  exact no_parallel_1threads_VB hM (hSVB hvS) (hSVB hu₀) hvz (hvw.symm ▸ hp_adj) hne_z
    hzt1 (hvw.symm ▸ hp_t) hzu (hvw.symm ▸ hp_end)

lemma subBranch_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} (hSVB : S ⊆ VB G)
    {u₀ y₁ y₂ : V} (hu₀ : u₀ ∈ S) (hy₁ : G.Adj u₀ y₁) (hy₂ : G.Adj u₀ y₂)
    (ht₁ : tLen G u₀ y₁ = 1) (ht₂ : tLen G u₀ y₂ = 1) (hne : y₁ ≠ y₂) :
    Disjoint (subBranch G hM S u₀ y₁) (subBranch G hM S u₀ y₂) := by
  unfold subBranch
  split_ifs with h1 h2
  · have hwne : otherEnd G u₀ y₁ ≠ otherEnd G u₀ y₂ := fun heq =>
      no_parallel_1threads_VB hM (hSVB hu₀) (hSVB h1) hy₁ hy₂ hne ht₁ ht₂ rfl heq.symm
    exact reachInB_branches_disjoint hM
      ((graphB_adj_iff hM).mpr ⟨hSVB hu₀, hSVB h1, y₁, hy₁, ht₁, rfl⟩)
      ((graphB_adj_iff hM).mpr ⟨hSVB hu₀, hSVB h2, y₂, hy₂, ht₂, rfl⟩) hwne
  · exact Finset.disjoint_empty_right _
  · exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_left _

lemma subBranch_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V}
    {u₀ y₁ y₂ : V} (hSconn : ∀ v ∈ S, ReachInB G hM S u₀ v)
    (hall1 : ∀ y, G.Adj u₀ y → tLen G u₀ y = 1 → otherEnd G u₀ y ∈ S → y = y₁ ∨ y = y₂) :
    S.erase u₀ = subBranch G hM S u₀ y₁ ∪ subBranch G hM S u₀ y₂ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxne, hxS⟩ := Finset.mem_erase.mp hx
    obtain ⟨p, hp⟩ := hSconn x hxS
    let q := p.toPath
    have hq_sup : ∀ z ∈ q.1.support, z ∈ S := fun z hz => hp z (walk_mem_support_toPath p hz)
    cases hq : q.1 with
    | nil => exact absurd rfl hxne.symm
    | @cons _ w _ huw r =>
      have hu0_not : u₀ ∉ r.support := by
        have hnd := q.2.support_nodup; rw [hq, Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      obtain ⟨_, _, y, huy, hyt1, hyw⟩ := (graphB_adj_iff hM).mp huw
      have hwS : w ∈ S := hq_sup w (by rw [hq]; simp)
      have hreach : ReachInB G hM (S.erase u₀) (otherEnd G u₀ y) x :=
        ⟨r.copy hyw.symm rfl, fun z hz => by
          rw [Walk.support_copy] at hz
          exact Finset.mem_erase.mpr ⟨fun heq => hu0_not (heq ▸ hz), hq_sup z (by rw [hq]; simp [hz])⟩⟩
      rcases hall1 y huy hyt1 (hyw.symm ▸ hwS) with rfl | rfl
      · refine Finset.mem_union_left _ ?_
        simp only [subBranch, hyw.symm ▸ hwS, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hx, hreach⟩
      · refine Finset.mem_union_right _ ?_
        simp only [subBranch, hyw.symm ▸ hwS, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hx, hreach⟩
  · intro hx
    rcases Finset.mem_union.mp hx with h | h <;> exact subBranch_subset_erase hM S u₀ _ h

/-- Solve a hanging branch `subBranch G hM S u₀ y` (all vertices in `S.erase u₀` are `(1, 1, 1)`),
returning a single colour `a : Fin 5` constraining `u₀` and a valid colouring `cb` of the branch. -/
lemma solve_hanging_subBranch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {S : Finset V} {u₀ y : V} (hSVB : S ⊆ VB G) (hS111 : ∀ v ∈ S.erase u₀, is111 G v)
    (hu₀ : u₀ ∈ S) (hy : G.Adj u₀ y) (_hyt1 : tLen G u₀ y = 1)
    (extCol : V → V → Fin 5) :
    ∃ (a : Fin 5) (cb : V → Fin 5),
      (otherEnd G u₀ y ∈ S → cb (otherEnd G u₀ y) = a) ∧
      (otherEnd G u₀ y ∉ S → extCol u₀ y = a) ∧
      (∀ v ∈ subBranch G hM S u₀ y, ∀ z, G.Adj v z → otherEnd G v z ∈ subBranch G hM S u₀ y →
        ¬ (cycleGraph 5).Adj (cb v) (cb (otherEnd G v z))) ∧
      (∀ v ∈ subBranch G hM S u₀ y, ∀ z, G.Adj v z → otherEnd G v z ∉ subBranch G hM S u₀ y →
        otherEnd G v z ≠ u₀ → ¬ (cycleGraph 5).Adj (cb v) (extCol v z)) := by
  by_cases hin : otherEnd G u₀ y ∈ S
  · let By := subBranch G hM S u₀ y
    let w := otherEnd G u₀ y
    let yp := otherPrev G u₀ y
    have hw_By : w ∈ By := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hy hin
    have hBy_conn := subBranch_conn hM hin
    have hyp_adj : G.Adj w yp := otherDart_adj G hy
    have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB hu₀))) hy
    have hyp_end : otherEnd G w yp = u₀ := congrArg Prod.fst ho
    have hyp_out : otherEnd G w yp ∉ By := hyp_end.symm ▸ not_mem_subBranch_self hM S u₀ y
    obtain ⟨cb, hcb_int, hcb_ext⟩ := exists_coloring_111_subtree hM By
      (fun v hv => hS111 v (subBranch_subset_erase hM S u₀ y hv)) w hw_By hBy_conn yp hyp_adj hyp_out extCol
    refine ⟨cb w, cb, fun _ => rfl, fun h => absurd hin h, hcb_int, fun v hv z hvz hnotB hneu0 => ?_⟩
    refine hcb_ext v hv z hvz hnotB fun heq => ?_
    have h1 : v = w := congrArg Prod.fst heq; have h2 : z = yp := congrArg Prod.snd heq
    subst h1; subst h2; exact hneu0 hyp_end
  · refine ⟨extCol u₀ y, fun _ => 0, fun h => absurd h hin, fun _ => rfl, ?_, ?_⟩ <;>
      (intro v hv; rw [subBranch_eq_empty_of_notMem hM hin] at hv; simp at hv)

/-- Solve a single-exit branch `subBranch G hM S u₀ y` (possibly empty when `(u_e, y_e) = (u₀, y)`!),
producing a `StrongPath` matrix `M` from `c u₀` directly to the exit target colour `b`! -/
lemma solve_one_exit_subBranch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {S : Finset V} {u₀ y u_e y_e : V} (hSVB : S ⊆ VB G) (hS111 : ∀ v ∈ S.erase u₀, is111 G v)
    (hu₀ : u₀ ∈ S) (hy : G.Adj u₀ y) (_hyt1 : tLen G u₀ y = 1)
    (hy_e_adj : G.Adj u_e y_e) (hy_e_out : otherEnd G u_e y_e ∉ S)
    (hloc : (u_e = u₀ ∧ y_e = y) ∨ u_e ∈ subBranch G hM S u₀ y)
    (extCol : V → V → Fin 5) :
    ∃ M : Fin 5 → Finset (Fin 5), StrongPath M ∧
      ∀ a b : Fin 5, b ∈ M a →
        ∃ cb : V → Fin 5,
          (otherEnd G u₀ y ∈ S → ¬ (cycleGraph 5).Adj a (cb (otherEnd G u₀ y))) ∧
          (u_e = u₀ → ¬ (cycleGraph 5).Adj a b) ∧
          (u_e ∈ subBranch G hM S u₀ y → ¬ (cycleGraph 5).Adj (cb u_e) b) ∧
          (∀ v ∈ subBranch G hM S u₀ y, ∀ z, G.Adj v z → otherEnd G v z ∈ subBranch G hM S u₀ y →
            ¬ (cycleGraph 5).Adj (cb v) (cb (otherEnd G v z))) ∧
          (∀ v ∈ subBranch G hM S u₀ y, ∀ z, G.Adj v z → otherEnd G v z ∉ subBranch G hM S u₀ y →
            otherEnd G v z ≠ u₀ → (v, z) ≠ (u_e, y_e) →
            ¬ (cycleGraph 5).Adj (cb v) (extCol v z)) := by
  rcases hloc with ⟨rfl, rfl⟩ | hue_in
  · refine ⟨nonAdjSet, strongPath_nonAdj, fun a b hb => ?_⟩
    have hna : ¬ (cycleGraph 5).Adj a b := mem_nonAdjSet.mp hb
    have hemp := subBranch_eq_empty_of_notMem hM hy_e_out
    refine ⟨fun _ => 0, fun hin => absurd hin hy_e_out, fun _ => hna,
      fun h => by rw [hemp] at h; simp at h,
      fun v hv => by rw [hemp] at hv; simp at hv,
      fun v hv => by rw [hemp] at hv; simp at hv⟩
  · have hin : otherEnd G u₀ y ∈ S := by
      by_contra hnot; rw [subBranch_eq_empty_of_notMem hM hnot] at hue_in; simp at hue_in
    let By := subBranch G hM S u₀ y
    let w := otherEnd G u₀ y
    let yp := otherPrev G u₀ y
    have hw_By : w ∈ By := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hy hin
    have hBy_conn := subBranch_conn hM hin
    have hyp_adj : G.Adj w yp := otherDart_adj G hy
    have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB hu₀))) hy
    have hyp_end : otherEnd G w yp = u₀ := congrArg Prod.fst ho
    have hyp_out : otherEnd G w yp ∉ By := hyp_end.symm ▸ not_mem_subBranch_self hM S u₀ y
    have hye_out_By : otherEnd G u_e y_e ∉ By := fun h => hy_e_out (subBranch_subset hM S u₀ y h)
    have hne_ex : (u_e, y_e) ≠ (w, yp) := fun heq => by
      have h1 : u_e = w := congrArg Prod.fst heq; have h2 : y_e = yp := congrArg Prod.snd heq
      subst h1; subst h2; exact hy_e_out (hyp_end.symm ▸ hu₀)
    obtain ⟨M, hMsp, hMext⟩ := exists_strongPath_branch hM By
      (fun v hv => hS111 v (subBranch_subset_erase hM S u₀ y hv)) w hw_By hBy_conn yp hyp_adj hyp_out
      u_e y_e hue_in hy_e_adj hye_out_By hne_ex extCol
    refine ⟨M, hMsp, fun a b hb => ?_⟩
    obtain ⟨cb, hcb_p, hcb_e, hcb_int, hcb_ext⟩ := hMext a b hb
    refine ⟨cb, fun _ => hcb_p, fun heq => absurd (heq ▸ hue_in) (not_mem_subBranch_self hM S u₀ y),
      fun _ => hcb_e, hcb_int, fun v hv z hvz hnotB hneu0 hnee => ?_⟩
    refine hcb_ext v hv z hvz hnotB ?_ hnee
    intro heq
    have h1 : v = w := congrArg Prod.fst heq; have h2 : z = yp := congrArg Prod.snd heq
    subst h1; subst h2; exact hneu0 hyp_end

/-- Helper: every dart of a `(1, 1, 1)`-vertex has `tLen = 1`. -/
lemma tLen_eq_one_of_is111 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v y : V}
    (hv : is111 G v) (hvy : G.Adj v y) : tLen G v y = 1 := by
  have hvVB : v ∈ VB G := (mem_VB G).mpr (Or.inr hv)
  have hsum := cntLen_sum_eq_deg hM (VB_subset_V3 G hvVB)
  have hge1 := tLen_ne_zero_of_mem_VB hM hvVB hvy
  have hle2 := hM.tLen_le_two (VB_subset_V3 G hvVB) hvy
  by_contra hne1
  have ht2 : tLen G v y = 2 := by omega
  have hpos : 0 < cntLen G v 2 :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hvy, ht2⟩⟩
  have := hv.1; have := hv.2; omega

/-- Helper: extract the two downward darts `d₁, d₂` of `u₀` in a `(1, 1, 1)`-subtree `S` besides `y₀`. -/
lemma extract_111_children {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (_hM : MinC5 G) {u₀ y₀ : V}
    (hu₀ : is111 G u₀) (hy₀ : G.Adj u₀ y₀) :
    ∃ d₁ d₂ : V, G.Adj u₀ d₁ ∧ G.Adj u₀ d₂ ∧ d₁ ≠ d₂ ∧ d₁ ≠ y₀ ∧ d₂ ≠ y₀ ∧
      ∀ y, G.Adj u₀ y → y = y₀ ∨ y = d₁ ∨ y = d₂ := by
  have hrem : ((G.neighborFinset u₀).erase y₀).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u₀ y₀).mpr hy₀),
      G.card_neighborFinset_eq_degree, hu₀.1]
  obtain ⟨d₁, d₂, hne12, hd12⟩ := Finset.card_eq_two.mp hrem
  have hd1_er : d₁ ∈ (G.neighborFinset u₀).erase y₀ := by rw [hd12]; simp
  have hd2_er : d₂ ∈ (G.neighborFinset u₀).erase y₀ := by rw [hd12]; simp
  refine ⟨d₁, d₂,
    (G.mem_neighborFinset u₀ d₁).mp (Finset.mem_of_mem_erase hd1_er),
    (G.mem_neighborFinset u₀ d₂).mp (Finset.mem_of_mem_erase hd2_er),
    hne12, (Finset.mem_erase.mp hd1_er).1, (Finset.mem_erase.mp hd2_er).1, fun y hy => ?_⟩
  by_cases h0 : y = y₀
  · exact Or.inl h0
  · have : y ∈ (G.neighborFinset u₀).erase y₀ := Finset.mem_erase.mpr ⟨h0, (G.mem_neighborFinset u₀ y).mpr hy⟩
    rw [hd12, Finset.mem_insert, Finset.mem_singleton] at this
    exact Or.inr this

/-! ### Part 1: Two-Exit Theorems (`exists_two_exits_111_subtree` and `activeTree_two_exits`) -/

/-- **Two-Exit `(1, 1, 1)`-Subtree Theorem:**
Given a connected `(1, 1, 1)`-subtree `S ⊆ VB G` with root `u₀ ∈ S`, parent dart `(u₀, y₀)` leaving `S`,
and TWO DISTINCT leaving exit darts `(u₁, y₁) ≠ (u₂, y₂)` (both `≠ (u₀, y₀)`), there exist three
`StrongPath` matrices `M0, M1, M2` such that for any `a` (parent), `x ∈ M0 a`, `b₁ ∈ M1 x`, `b₂ ∈ M2 x`,
there is a valid colouring `c` of `S` matching `a` at `(u₀, y₀)`, `b₁` at `(u₁, y₁)`, `b₂` at `(u₂, y₂)`,
and `extCol` on all other leaving `1`-threads of `S`. -/
theorem exists_two_exits_111_subtree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    (S : Finset V) (hS111 : ∀ v ∈ S, is111 G v)
    (u₀ : V) (hu₀ : u₀ ∈ S) (hSconn : ∀ v ∈ S, ReachInB G hM S u₀ v)
    (y₀ : V) (hy₀_adj : G.Adj u₀ y₀) (hy₀_out : otherEnd G u₀ y₀ ∉ S)
    (u₁ y₁ u₂ y₂ : V) (hu₁ : u₁ ∈ S) (hy₁_adj : G.Adj u₁ y₁) (hy₁_out : otherEnd G u₁ y₁ ∉ S)
    (hu₂ : u₂ ∈ S) (hy₂_adj : G.Adj u₂ y₂) (hy₂_out : otherEnd G u₂ y₂ ∉ S)
    (hne₁ : (u₁, y₁) ≠ (u₀, y₀)) (hne₂ : (u₂, y₂) ≠ (u₀, y₀)) (hne₁₂ : (u₁, y₁) ≠ (u₂, y₂))
    (extCol : V → V → Fin 5) :
    ∃ M0 M1 M2 : Fin 5 → Finset (Fin 5), StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧
      ∀ a x b₁ b₂ : Fin 5, x ∈ M0 a → b₁ ∈ M1 x → b₂ ∈ M2 x →
        ∃ c : V → Fin 5,
          ¬ (cycleGraph 5).Adj a (c u₀) ∧
          ¬ (cycleGraph 5).Adj (c u₁) b₁ ∧
          ¬ (cycleGraph 5).Adj (c u₂) b₂ ∧
          (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∈ S →
            ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
          (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∉ S →
            (v, y) ≠ (u₀, y₀) → (v, y) ≠ (u₁, y₁) → (v, y) ≠ (u₂, y₂) →
            ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S u₀ y₀ with
  | ind n ih =>
    have hSVB : S ⊆ VB G := fun v hv => (mem_VB G).mpr (Or.inr (hS111 v hv))
    have hS111_er : ∀ v ∈ S.erase u₀, is111 G v := fun v hv => hS111 v (Finset.mem_of_mem_erase hv)
    obtain ⟨d₁, d₂, hd1_adj, hd2_adj, hne_d, hd1_ne0, hd2_ne0, hu0_all⟩ :=
      extract_111_children hM (hS111 u₀ hu₀) hy₀_adj
    have hd1_t1 : tLen G u₀ d₁ = 1 := tLen_eq_one_of_is111 hM (hS111 u₀ hu₀) hd1_adj
    have hd2_t1 : tLen G u₀ d₂ = 1 := tLen_eq_one_of_is111 hM (hS111 u₀ hu₀) hd2_adj
    have hdisj : Disjoint (subBranch G hM S u₀ d₁) (subBranch G hM S u₀ d₂) :=
      subBranch_disjoint hM hSVB hu₀ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d
    have hcov : S.erase u₀ = subBranch G hM S u₀ d₁ ∪ subBranch G hM S u₀ d₂ :=
      subBranch_cover hM hSconn fun y hy _ hin => by
        rcases hu0_all y hy with rfl | rfl | rfl
        · exact absurd hin hy₀_out
        · exact Or.inl rfl
        · exact Or.inr rfl
    -- Locate each exit (u_i, y_i) on side d₁ or side d₂!
    have hloc : ∀ (ue ye : V), ue ∈ S → G.Adj ue ye → (ue, ye) ≠ (u₀, y₀) →
        ((ue = u₀ ∧ ye = d₁) ∨ ue ∈ subBranch G hM S u₀ d₁) ∨
        ((ue = u₀ ∧ ye = d₂) ∨ ue ∈ subBranch G hM S u₀ d₂) := by
      intro ue ye hue hye hne0
      by_cases h0 : ue = u₀
      · subst h0
        rcases hu0_all ye hye with h | h | h
        · rw [h] at hne0; exact absurd rfl hne0
        · exact Or.inl (Or.inl ⟨rfl, h⟩)
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · have hmem : ue ∈ subBranch G hM S u₀ d₁ ∪ subBranch G hM S u₀ d₂ := by
          rw [← hcov]; exact Finset.mem_erase.mpr ⟨h0, hue⟩
        rcases Finset.mem_union.mp hmem with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
    -- Helper for SPLIT AT u₀ (exit 1 on side s₁, exit 2 on side s₂, {s₁, s₂} = {d₁, d₂})!
    have hsplit_here : ∀ (s₁ s₂ : V),
        G.Adj u₀ s₁ → G.Adj u₀ s₂ → tLen G u₀ s₁ = 1 → tLen G u₀ s₂ = 1 → s₁ ≠ s₂ →
        (∀ y, G.Adj u₀ y → y = y₀ ∨ y = s₁ ∨ y = s₂) →
        Disjoint (subBranch G hM S u₀ s₁) (subBranch G hM S u₀ s₂) →
        S.erase u₀ = subBranch G hM S u₀ s₁ ∪ subBranch G hM S u₀ s₂ →
        ((u₁ = u₀ ∧ y₁ = s₁) ∨ u₁ ∈ subBranch G hM S u₀ s₁) →
        ((u₂ = u₀ ∧ y₂ = s₂) ∨ u₂ ∈ subBranch G hM S u₀ s₂) →
        ∃ M0 M1 M2 : Fin 5 → Finset (Fin 5), StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧
          ∀ a x b₁ b₂ : Fin 5, x ∈ M0 a → b₁ ∈ M1 x → b₂ ∈ M2 x →
            ∃ c : V → Fin 5, ¬ (cycleGraph 5).Adj a (c u₀) ∧ ¬ (cycleGraph 5).Adj (c u₁) b₁ ∧
              ¬ (cycleGraph 5).Adj (c u₂) b₂ ∧
              (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∈ S → ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
              (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∉ S →
                (v, y) ≠ (u₀, y₀) → (v, y) ≠ (u₁, y₁) → (v, y) ≠ (u₂, y₂) →
                ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
      intro s₁ s₂ hs1 hs2 ht1 ht2 hnes hall_s hdisj_s hcov_s hl1 hl2
      obtain ⟨M1, hM1, hM1ext⟩ := solve_one_exit_subBranch hM hSVB hS111_er hu₀ hs1 ht1 hy₁_adj hy₁_out hl1 extCol
      obtain ⟨M2, hM2, hM2ext⟩ := solve_one_exit_subBranch hM hSVB hS111_er hu₀ hs2 ht2 hy₂_adj hy₂_out hl2 extCol
      refine ⟨nonAdjSet, M1, M2, strongPath_nonAdj, hM1, hM2, fun a x b₁ b₂ hx hb1 hb2 => ?_⟩
      obtain ⟨c₁, hc1_p, hc1_0, hc1_b, hc1_int, hc1_ext⟩ := hM1ext x b₁ hb1
      obtain ⟨c₂, hc2_p, hc2_0, hc2_b, hc2_int, hc2_ext⟩ := hM2ext x b₂ hb2
      let B₁ := subBranch G hM S u₀ s₁
      let B₂ := subBranch G hM S u₀ s₂
      let c : V → Fin 5 := fun v => if v = u₀ then x else if v ∈ B₁ then c₁ v else c₂ v
      refine ⟨c, by simp only [c, ↓reduceIte]; exact mem_nonAdjSet.mp hx, ?_, ?_, ?_, ?_⟩
      · rcases hl1 with ⟨hu10, _⟩ | hu1B
        · simp only [c, hu10, ↓reduceIte]; exact hc1_0 hu10
        · have hne : u₁ ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s₁ (h ▸ hu1B)
          have hmem : u₁ ∈ B₁ := hu1B
          simp only [c, hne, hmem, ↓reduceIte]; exact hc1_b hu1B
      · rcases hl2 with ⟨hu20, _⟩ | hu2B
        · simp only [c, hu20, ↓reduceIte]; exact hc2_0 hu20
        · have hne : u₂ ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s₂ (h ▸ hu2B)
          have hnot1 : u₂ ∉ B₁ := Finset.disjoint_right.mp hdisj_s hu2B
          simp only [c, hne, hnot1, ↓reduceIte]; exact hc2_b hu2B
      · intro v hv y hvy hend
        have hyt1 := tLen_eq_one_of_is111 hM (hS111 v hv) hvy
        by_cases hvu : v = u₀
        · subst hvu
          have hne_end := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hvy
          rcases hall_s y hvy with hy0 | hy1 | hy2
          · rw [hy0] at hend; exact absurd hend hy₀_out
          · rw [hy1]
            have hmem1 : otherEnd G v s₁ ∈ B₁ :=
              mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hs1 (hy1 ▸ hend)
            simp only [c, ↓reduceIte, hy1 ▸ hne_end, hmem1]
            exact hc1_p (hy1 ▸ hend)
          · rw [hy2]
            have hmem2 : otherEnd G v s₂ ∈ B₂ :=
              mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hs2 (hy2 ▸ hend)
            have hnot1 : otherEnd G v s₂ ∉ B₁ := Finset.disjoint_right.mp hdisj_s hmem2
            simp only [c, ↓reduceIte, hy2 ▸ hne_end, hnot1]
            exact hc2_p (hy2 ▸ hend)
        · have hv_er : v ∈ B₁ ∪ B₂ := by rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
          rcases Finset.mem_union.mp hv_er with hv1 | hv2
          · by_cases heu : otherEnd G v y = u₀
            · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hSVB hu₀ hs1 ht1 hv1 hvy hyt1 heu
              have hin1 : otherEnd G u₀ s₁ ∈ S := hvw ▸ hv
              simp only [c, hvu, hv1, heu, ↓reduceIte]
              rw [hvw]; exact fun h => hc1_p hin1 h.symm
            · have hm1 : otherEnd G v y ∈ B₁ := subBranch_stay hM hSVB hv1 hvy hyt1 hend heu
              simp only [c, hvu, hv1, heu, hm1, ↓reduceIte]; exact hc1_int v hv1 y hvy hm1
          · have hv_not1 : v ∉ B₁ := Finset.disjoint_right.mp hdisj_s hv2
            by_cases heu : otherEnd G v y = u₀
            · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hSVB hu₀ hs2 ht2 hv2 hvy hyt1 heu
              have hin2 : otherEnd G u₀ s₂ ∈ S := hvw ▸ hv
              simp only [c, hvu, hv_not1, heu, ↓reduceIte]
              rw [hvw]; exact fun h => hc2_p hin2 h.symm
            · have hm2 : otherEnd G v y ∈ B₂ := subBranch_stay hM hSVB hv2 hvy hyt1 hend heu
              have hnot1 : otherEnd G v y ∉ B₁ := Finset.disjoint_right.mp hdisj_s hm2
              simp only [c, hvu, hv_not1, heu, hnot1, ↓reduceIte]; exact hc2_int v hv2 y hvy hm2
      · intro v hv y hvy hout hne0 hne_e1 hne_e2
        by_cases hvu : v = u₀
        · subst hvu
          rcases hall_s y hvy with hy0 | hy1 | hy2
          · rw [hy0] at hne0; exact absurd rfl hne0
          · rcases hl1 with ⟨hu10, hy1eq⟩ | hu1B
            · rw [hu10, hy1eq] at hne_e1; rw [hy1] at hne_e1; exact absurd rfl hne_e1
            · exfalso; rw [hy1] at hout; rw [subBranch_eq_empty_of_notMem hM hout] at hu1B; simp at hu1B
          · rcases hl2 with ⟨hu20, hy2eq⟩ | hu2B
            · rw [hu20, hy2eq] at hne_e2; rw [hy2] at hne_e2; exact absurd rfl hne_e2
            · exfalso; rw [hy2] at hout; rw [subBranch_eq_empty_of_notMem hM hout] at hu2B; simp at hu2B
        · have hv_er : v ∈ B₁ ∪ B₂ := by rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
          have heu : otherEnd G v y ≠ u₀ := fun h => hout (h.symm ▸ hu₀)
          rcases Finset.mem_union.mp hv_er with hv1 | hv2
          · have hnotB : otherEnd G v y ∉ B₁ := fun h => hout (subBranch_subset hM S u₀ s₁ h)
            simp only [c, hvu, hv1, ↓reduceIte]; exact hc1_ext v hv1 y hvy hnotB heu hne_e1
          · have hv_not1 : v ∉ B₁ := Finset.disjoint_right.mp hdisj_s hv2
            have hnotB : otherEnd G v y ∉ B₂ := fun h => hout (subBranch_subset hM S u₀ s₂ h)
            simp only [c, hvu, hv_not1, ↓reduceIte]; exact hc2_ext v hv2 y hvy hnotB heu hne_e2
    -- Helper for BOTH EXITS IN ONE SIDE `s_both` (hanging side `s_hang`)!
    have hboth_side : ∀ (s_both s_hang : V),
        G.Adj u₀ s_both → G.Adj u₀ s_hang → tLen G u₀ s_both = 1 → tLen G u₀ s_hang = 1 → s_both ≠ s_hang →
        (∀ y, G.Adj u₀ y → y = y₀ ∨ y = s_both ∨ y = s_hang) →
        Disjoint (subBranch G hM S u₀ s_both) (subBranch G hM S u₀ s_hang) →
        S.erase u₀ = subBranch G hM S u₀ s_both ∪ subBranch G hM S u₀ s_hang →
        ((u₁ = u₀ ∧ y₁ = s_both) ∨ u₁ ∈ subBranch G hM S u₀ s_both) →
        ((u₂ = u₀ ∧ y₂ = s_both) ∨ u₂ ∈ subBranch G hM S u₀ s_both) →
        ∃ M0 M1 M2 : Fin 5 → Finset (Fin 5), StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧
          ∀ a x b₁ b₂ : Fin 5, x ∈ M0 a → b₁ ∈ M1 x → b₂ ∈ M2 x →
            ∃ c : V → Fin 5, ¬ (cycleGraph 5).Adj a (c u₀) ∧ ¬ (cycleGraph 5).Adj (c u₁) b₁ ∧
              ¬ (cycleGraph 5).Adj (c u₂) b₂ ∧
              (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∈ S → ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
              (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∉ S →
                (v, y) ≠ (u₀, y₀) → (v, y) ≠ (u₁, y₁) → (v, y) ≠ (u₂, y₂) →
                ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
      intro s_both s_hang hsb hsh htb hth hnes hall_s hdisj_s hcov_s hl1 hl2
      -- Cannot have u_i = u₀ and y_i = s_both since both exits are distinct and subBranch would be empty!
      have hu1B : u₁ ∈ subBranch G hM S u₀ s_both := by
        rcases hl1 with ⟨hu10, hy1eq⟩ | h
        · exfalso
          have hemp : subBranch G hM S u₀ s_both = ∅ :=
            subBranch_eq_empty_of_notMem hM (by rw [← hy1eq, ← hu10]; exact hy₁_out)
          rcases hl2 with ⟨hu20, hy2eq⟩ | hu2B
          · exact hne₁₂ (Prod.ext (hu10.trans hu20.symm) (hy1eq.trans hy2eq.symm))
          · rw [hemp] at hu2B; simp at hu2B
        · exact h
      have hu2B : u₂ ∈ subBranch G hM S u₀ s_both := by
        rcases hl2 with ⟨hu20, hy2eq⟩ | h
        · exfalso
          have hemp : subBranch G hM S u₀ s_both = ∅ :=
            subBranch_eq_empty_of_notMem hM (by rw [← hy2eq, ← hu20]; exact hy₂_out)
          rw [hemp] at hu1B; simp at hu1B
        · exact h
      have hin : otherEnd G u₀ s_both ∈ S := by
        by_contra hnot; rw [subBranch_eq_empty_of_notMem hM hnot] at hu1B; simp at hu1B
      let Bb := subBranch G hM S u₀ s_both
      let w := otherEnd G u₀ s_both
      let yp := otherPrev G u₀ s_both
      have hw_Bb : w ∈ Bb := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hsb hin
      have hBb_conn := subBranch_conn hM hin
      have hBb_lt : Bb.card < n := by rw [← hcard]; exact subBranch_card_lt hM hu₀ s_both
      have hyp_adj : G.Adj w yp := otherDart_adj G hsb
      have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB hu₀))) hsb
      have hyp_end : otherEnd G w yp = u₀ := congrArg Prod.fst ho
      have hyp_out : otherEnd G w yp ∉ Bb := hyp_end.symm ▸ not_mem_subBranch_self hM S u₀ s_both
      have h1outB : otherEnd G u₁ y₁ ∉ Bb := fun h => hy₁_out (subBranch_subset hM S u₀ s_both h)
      have h2outB : otherEnd G u₂ y₂ ∉ Bb := fun h => hy₂_out (subBranch_subset hM S u₀ s_both h)
      have hne1p : (u₁, y₁) ≠ (w, yp) := fun heq => by
        have h1 : u₁ = w := congrArg Prod.fst heq; have h2 : y₁ = yp := congrArg Prod.snd heq
        subst h1; subst h2; exact hy₁_out (hyp_end.symm ▸ hu₀)
      have hne2p : (u₂, y₂) ≠ (w, yp) := fun heq => by
        have h1 : u₂ = w := congrArg Prod.fst heq; have h2 : y₂ = yp := congrArg Prod.snd heq
        subst h1; subst h2; exact hy₂_out (hyp_end.symm ▸ hu₀)
      obtain ⟨M0', M1, M2, hM0', hM1, hM2, hBb_ext⟩ := ih Bb.card hBb_lt Bb
        (fun v hv => hS111 v (subBranch_subset hM S u₀ s_both hv)) w hw_Bb hBb_conn yp hyp_adj hyp_out
        hu1B h1outB hu2B h2outB hne1p hne2p rfl
      obtain ⟨ah, ch, hch_in, hch_out, hch_int, hch_ext⟩ :=
        solve_hanging_subBranch hM hSVB hS111_er hu₀ hsh hth extCol
      refine ⟨fun a => (nonAdjSet a ∩ nonAdjSet ah).biUnion M0', M1, M2,
        strongPath_prestep hM0' (by rw [card_nonAdjSet]), hM1, hM2, fun a x b₁ b₂ hx hb1 hb2 => ?_⟩
      obtain ⟨c₀, hc₀_in, hxM0'⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hc₀a, hc₀h⟩ := Finset.mem_inter.mp hc₀_in
      rw [mem_nonAdjSet] at hc₀a hc₀h
      obtain ⟨cb, hcb_p, hcb_e1, hcb_e2, hcb_int, hcb_ext⟩ := hBb_ext c₀ x b₁ b₂ hxM0' hb1 hb2
      let c : V → Fin 5 := fun v => if v = u₀ then c₀ else if v ∈ Bb then cb v else ch v
      have hu1_ne : u₁ ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s_both (h ▸ hu1B)
      have hu2_ne : u₂ ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s_both (h ▸ hu2B)
      have hu1_Bb : u₁ ∈ Bb := hu1B
      have hu2_Bb : u₂ ∈ Bb := hu2B
      refine ⟨c, by simp only [c, ↓reduceIte]; exact hc₀a,
        by simp only [c, hu1_ne, hu1_Bb, ↓reduceIte]; exact hcb_e1,
        by simp only [c, hu2_ne, hu2_Bb, ↓reduceIte]; exact hcb_e2, ?_, ?_⟩
      · intro v hv y hvy hend
        have hyt1 := tLen_eq_one_of_is111 hM (hS111 v hv) hvy
        by_cases hvu : v = u₀
        · subst hvu
          have hne_end := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hvy
          rcases hall_s y hvy with hy0 | hyb | hyh
          · rw [hy0] at hend; exact absurd hend hy₀_out
          · rw [hyb]
            have hwne : w ≠ v := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hsb
            simp only [c, ↓reduceIte, show otherEnd G v s_both = w from rfl, hwne, hw_Bb]
            exact hcb_p
          · rw [hyh]
            have hmemh : otherEnd G v s_hang ∈ subBranch G hM S v s_hang :=
              mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hsh (hyh ▸ hend)
            have hnotB : otherEnd G v s_hang ∉ Bb := Finset.disjoint_right.mp hdisj_s hmemh
            simp only [c, ↓reduceIte, hyh ▸ hne_end, hnotB, hch_in (hyh ▸ hend)]
            exact fun h => hc₀h h.symm
        · have hv_er : v ∈ Bb ∪ subBranch G hM S u₀ s_hang := by
            rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
          rcases Finset.mem_union.mp hv_er with hvb | hvh
          · by_cases heu : otherEnd G v y = u₀
            · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hSVB hu₀ hsb htb hvb hvy hyt1 heu
              simp only [c, hvu, hvb, heu, ↓reduceIte]
              rw [hvw]; exact fun h => hcb_p h.symm
            · have hmB : otherEnd G v y ∈ Bb := subBranch_stay hM hSVB hvb hvy hyt1 hend heu
              simp only [c, hvu, hvb, heu, hmB, ↓reduceIte]; exact hcb_int v hvb y hvy hmB
          · have hv_notB : v ∉ Bb := Finset.disjoint_right.mp hdisj_s hvh
            by_cases heu : otherEnd G v y = u₀
            · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hSVB hu₀ hsh hth hvh hvy hyt1 heu
              have hinh : otherEnd G u₀ s_hang ∈ S := hvw ▸ hv
              simp only [c, hvu, hv_notB, heu, ↓reduceIte]
              rw [hvw, hch_in hinh]; exact hc₀h
            · have hmh : otherEnd G v y ∈ subBranch G hM S u₀ s_hang := subBranch_stay hM hSVB hvh hvy hyt1 hend heu
              have hnotB : otherEnd G v y ∉ Bb := Finset.disjoint_right.mp hdisj_s hmh
              simp only [c, hvu, hv_notB, heu, hnotB, ↓reduceIte]; exact hch_int v hvh y hvy hmh
      · intro v hv y hvy hout hne0 hne_e1 hne_e2
        by_cases hvu : v = u₀
        · subst hvu
          simp only [c, ↓reduceIte]
          rcases hall_s y hvy with hy0 | hyb | hyh
          · rw [hy0] at hne0; exact absurd rfl hne0
          · rw [hyb] at hout; exact absurd hin hout
          · rw [hyh, hch_out (hyh ▸ hout)]; exact fun h => hc₀h h.symm
        · have hv_er : v ∈ Bb ∪ subBranch G hM S u₀ s_hang := by
            rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
          have heu : otherEnd G v y ≠ u₀ := fun h => hout (h.symm ▸ hu₀)
          rcases Finset.mem_union.mp hv_er with hvb | hvh
          · have hnotB : otherEnd G v y ∉ Bb := fun h => hout (subBranch_subset hM S u₀ s_both h)
            have hnep : (v, y) ≠ (w, yp) := fun heq => by
              have h1 : v = w := congrArg Prod.fst heq; have h2 : y = yp := congrArg Prod.snd heq
              subst h1; subst h2; exact heu hyp_end
            simp only [c, hvu, hvb, ↓reduceIte]; exact hcb_ext v hvb y hvy hnotB hnep hne_e1 hne_e2
          · have hv_notB : v ∉ Bb := Finset.disjoint_right.mp hdisj_s hvh
            have hnotH : otherEnd G v y ∉ subBranch G hM S u₀ s_hang :=
              fun h => hout (subBranch_subset hM S u₀ s_hang h)
            simp only [c, hvu, hv_notB, ↓reduceIte]; exact hch_ext v hvh y hvy hnotH heu
    -- Dispatch across the 4 side combinations of (exit 1, exit 2)!
    have hu0_all_sw : ∀ y, G.Adj u₀ y → y = y₀ ∨ y = d₂ ∨ y = d₁ := fun y hy => by
      rcases hu0_all y hy with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
    rcases hloc u₁ y₁ hu₁ hy₁_adj hne₁ with hl1_1 | hl1_2 <;>
      rcases hloc u₂ y₂ hu₂ hy₂_adj hne₂ with hl2_1 | hl2_2
    · exact hboth_side d₁ d₂ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hu0_all hdisj hcov hl1_1 hl2_1
    · exact hsplit_here d₁ d₂ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hu0_all hdisj hcov hl1_1 hl2_2
    · -- Exit 1 on d₂, Exit 2 on d₁: swap sides in hsplit_here!
      exact hsplit_here d₂ d₁ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hu0_all_sw hdisj.symm
        (by rw [hcov, Finset.union_comm]) hl1_2 hl2_1
    · exact hboth_side d₂ d₁ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hu0_all_sw hdisj.symm
        (by rw [hcov, Finset.union_comm]) hl1_2 hl2_2

/-- **Two-Exit Active Type-B Tree Theorem (`activeTree_two_exits`):**
Given an active Type-B tree `T = compB G hM r` (`is211 G r`) and two distinct leaving `1`-thread
darts `(u₁, y₁) ≠ (u₂, y₂)` (`u₁, u₂ ∈ T`, `tLen = 1`, `otherEnd ∉ T`), EITHER:
- **Split at `r`:** `∃ M1 M2, StrongPath M1 ∧ StrongPath M2` directly from `c r`, OR
- **Split below `r`:** `∃ x_r M0 M1 M2, StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2` with `c r ∈ nonAdjSet x_r`
  and `x ∈ M0 (c r)`. -/
theorem activeTree_two_exits {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {r : V} (hr : is211 G r)
    (u₁ y₁ u₂ y₂ : V) (hu₁ : u₁ ∈ compB G hM r) (hy₁_adj : G.Adj u₁ y₁) (hy₁_t1 : tLen G u₁ y₁ = 1)
    (hy₁_out : otherEnd G u₁ y₁ ∉ compB G hM r)
    (hu₂ : u₂ ∈ compB G hM r) (hy₂_adj : G.Adj u₂ y₂) (hy₂_t1 : tLen G u₂ y₂ = 1)
    (hy₂_out : otherEnd G u₂ y₂ ∉ compB G hM r)
    (hne₁₂ : (u₁, y₁) ≠ (u₂, y₂))
    (extCol : V → V → Fin 5) :
    (∃ M1 M2 : Fin 5 → Finset (Fin 5), StrongPath M1 ∧ StrongPath M2 ∧
      ∀ cr b₁ b₂ : Fin 5, b₁ ∈ M1 cr → b₂ ∈ M2 cr →
        ∃ c : V → Fin 5, c r = cr ∧
          ¬ (cycleGraph 5).Adj (c u₁) b₁ ∧ ¬ (cycleGraph 5).Adj (c u₂) b₂ ∧
          (∀ v ∈ compB G hM r, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∈ compB G hM r →
            ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
          (∀ v ∈ compB G hM r, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∉ compB G hM r →
            (v, y) ≠ (u₁, y₁) → (v, y) ≠ (u₂, y₂) → ¬ (cycleGraph 5).Adj (c v) (extCol v y))) ∨
    (∃ (x_r : Fin 5) (M0 M1 M2 : Fin 5 → Finset (Fin 5)),
      StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧
      ∀ cr ∈ nonAdjSet x_r, ∀ x ∈ M0 cr, ∀ b₁ ∈ M1 x, ∀ b₂ ∈ M2 x,
        ∃ c : V → Fin 5, c r = cr ∧
          ¬ (cycleGraph 5).Adj (c u₁) b₁ ∧ ¬ (cycleGraph 5).Adj (c u₂) b₂ ∧
          (∀ v ∈ compB G hM r, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∈ compB G hM r →
            ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
          (∀ v ∈ compB G hM r, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∉ compB G hM r →
            (v, y) ≠ (u₁, y₁) → (v, y) ≠ (u₂, y₂) → ¬ (cycleGraph 5).Adj (c v) (extCol v y))) := by
  let T := compB G hM r
  have hrT : r ∈ T := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr))
  have hTVB : T ⊆ VB G := compB_subset_VB G hM r
  have hT111 : ∀ v ∈ T.erase r, is111 G v := fun v hv => activeB_erase_root_111 hM hr hv
  obtain ⟨d₁, d₂, y2t, hd1_adj, hd2_adj, _, hd1_t1, hd2_t1, hy2t_t, hne_d, _, _, hr_all⟩ :=
    extract_211_darts hM hr
  have hall1_r : ∀ y, G.Adj r y → tLen G r y = 1 → y = d₁ ∨ y = d₂ := fun y hy ht1 => by
    rcases hr_all y hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [hy2t_t] at ht1; omega
  have hdisj : Disjoint (subBranch G hM T r d₁) (subBranch G hM T r d₂) :=
    subBranch_disjoint hM hTVB hrT hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d
  have hcov : T.erase r = subBranch G hM T r d₁ ∪ subBranch G hM T r d₂ :=
    subBranch_cover hM (fun v hv => compB_reachInB hM hrT hv) fun y hy ht1 _ => hall1_r y hy ht1
  have hloc : ∀ (ue ye : V), ue ∈ T → G.Adj ue ye → tLen G ue ye = 1 →
      ((ue = r ∧ ye = d₁) ∨ ue ∈ subBranch G hM T r d₁) ∨
      ((ue = r ∧ ye = d₂) ∨ ue ∈ subBranch G hM T r d₂) := by
    intro ue ye hue hye hyt1
    by_cases h0 : ue = r
    · subst h0
      rcases hall1_r ye hye hyt1 with h | h
      · exact Or.inl (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · have hmem : ue ∈ subBranch G hM T r d₁ ∪ subBranch G hM T r d₂ := by
        rw [← hcov]; exact Finset.mem_erase.mpr ⟨h0, hue⟩
      rcases Finset.mem_union.mp hmem with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  -- Helper: split at r (exit 1 on s₁, exit 2 on s₂)!
  have hsplit_r : ∀ (s₁ s₂ : V),
      G.Adj r s₁ → G.Adj r s₂ → tLen G r s₁ = 1 → tLen G r s₂ = 1 → s₁ ≠ s₂ →
      (∀ y, G.Adj r y → tLen G r y = 1 → y = s₁ ∨ y = s₂) →
      Disjoint (subBranch G hM T r s₁) (subBranch G hM T r s₂) →
      T.erase r = subBranch G hM T r s₁ ∪ subBranch G hM T r s₂ →
      ((u₁ = r ∧ y₁ = s₁) ∨ u₁ ∈ subBranch G hM T r s₁) →
      ((u₂ = r ∧ y₂ = s₂) ∨ u₂ ∈ subBranch G hM T r s₂) →
      ∃ M1 M2 : Fin 5 → Finset (Fin 5), StrongPath M1 ∧ StrongPath M2 ∧
        ∀ cr b₁ b₂ : Fin 5, b₁ ∈ M1 cr → b₂ ∈ M2 cr →
          ∃ c : V → Fin 5, c r = cr ∧ ¬ (cycleGraph 5).Adj (c u₁) b₁ ∧ ¬ (cycleGraph 5).Adj (c u₂) b₂ ∧
            (∀ v ∈ T, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∈ T →
              ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
            (∀ v ∈ T, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∉ T →
              (v, y) ≠ (u₁, y₁) → (v, y) ≠ (u₂, y₂) → ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
    intro s₁ s₂ hs1 hs2 ht1 ht2 hnes hall1_s hdisj_s hcov_s hl1 hl2
    obtain ⟨M1, hM1, hM1ext⟩ := solve_one_exit_subBranch hM hTVB hT111 hrT hs1 ht1 hy₁_adj hy₁_out hl1 extCol
    obtain ⟨M2, hM2, hM2ext⟩ := solve_one_exit_subBranch hM hTVB hT111 hrT hs2 ht2 hy₂_adj hy₂_out hl2 extCol
    refine ⟨M1, M2, hM1, hM2, fun cr b₁ b₂ hb1 hb2 => ?_⟩
    obtain ⟨c₁, hc1_p, hc1_0, hc1_b, hc1_int, hc1_ext⟩ := hM1ext cr b₁ hb1
    obtain ⟨c₂, hc2_p, hc2_0, hc2_b, hc2_int, hc2_ext⟩ := hM2ext cr b₂ hb2
    let B₁ := subBranch G hM T r s₁
    let B₂ := subBranch G hM T r s₂
    let c : V → Fin 5 := fun v => if v = r then cr else if v ∈ B₁ then c₁ v else c₂ v
    refine ⟨c, by simp only [c, ↓reduceIte], ?_, ?_, ?_, ?_⟩
    · rcases hl1 with ⟨hu1r, _⟩ | hu1B
      · simp only [c, hu1r, ↓reduceIte]; exact hc1_0 hu1r
      · have hne : u₁ ≠ r := fun h => not_mem_subBranch_self hM T r s₁ (h ▸ hu1B)
        have hmem : u₁ ∈ B₁ := hu1B
        simp only [c, hne, hmem, ↓reduceIte]; exact hc1_b hu1B
    · rcases hl2 with ⟨hu2r, _⟩ | hu2B
      · simp only [c, hu2r, ↓reduceIte]; exact hc2_0 hu2r
      · have hne : u₂ ≠ r := fun h => not_mem_subBranch_self hM T r s₂ (h ▸ hu2B)
        have hnot1 : u₂ ∉ B₁ := Finset.disjoint_right.mp hdisj_s hu2B
        simp only [c, hne, hnot1, ↓reduceIte]; exact hc2_b hu2B
    · intro v hv y hvy hyt1 hend
      by_cases hvr : v = r
      · subst hvr
        have hne_end := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hvy
        rcases hall1_s y hvy hyt1 with hy1 | hy2
        · rw [hy1]
          have hmem1 : otherEnd G v s₁ ∈ B₁ :=
            mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hTVB hrT)) hs1 (hy1 ▸ hend)
          simp only [c, ↓reduceIte, hy1 ▸ hne_end, hmem1]; exact hc1_p (hy1 ▸ hend)
        · rw [hy2]
          have hmem2 : otherEnd G v s₂ ∈ B₂ :=
            mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hTVB hrT)) hs2 (hy2 ▸ hend)
          have hnot1 : otherEnd G v s₂ ∉ B₁ := Finset.disjoint_right.mp hdisj_s hmem2
          simp only [c, ↓reduceIte, hy2 ▸ hne_end, hnot1]; exact hc2_p (hy2 ▸ hend)
      · have hv_er : v ∈ B₁ ∪ B₂ := by rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
        rcases Finset.mem_union.mp hv_er with hv1 | hv2
        · by_cases her : otherEnd G v y = r
          · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hTVB hrT hs1 ht1 hv1 hvy hyt1 her
            have hin1 : otherEnd G r s₁ ∈ T := hvw ▸ hv
            simp only [c, hvr, hv1, her, ↓reduceIte]; rw [hvw]; exact fun h => hc1_p hin1 h.symm
          · have hm1 : otherEnd G v y ∈ B₁ := subBranch_stay hM hTVB hv1 hvy hyt1 hend her
            simp only [c, hvr, hv1, her, hm1, ↓reduceIte]; exact hc1_int v hv1 y hvy hm1
        · have hv_not1 : v ∉ B₁ := Finset.disjoint_right.mp hdisj_s hv2
          by_cases her : otherEnd G v y = r
          · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hTVB hrT hs2 ht2 hv2 hvy hyt1 her
            have hin2 : otherEnd G r s₂ ∈ T := hvw ▸ hv
            simp only [c, hvr, hv_not1, her, ↓reduceIte]; rw [hvw]; exact fun h => hc2_p hin2 h.symm
          · have hm2 : otherEnd G v y ∈ B₂ := subBranch_stay hM hTVB hv2 hvy hyt1 hend her
            have hnot1 : otherEnd G v y ∉ B₁ := Finset.disjoint_right.mp hdisj_s hm2
            simp only [c, hvr, hv_not1, her, hnot1, ↓reduceIte]; exact hc2_int v hv2 y hvy hm2
    · intro v hv y hvy hyt1 hout hne_e1 hne_e2
      by_cases hvr : v = r
      · subst hvr
        rcases hall1_s y hvy hyt1 with hy1 | hy2
        · rcases hl1 with ⟨hu1r, hy1eq⟩ | hu1B
          · rw [hu1r, hy1eq] at hne_e1; rw [hy1] at hne_e1; exact absurd rfl hne_e1
          · exfalso; rw [hy1] at hout; rw [subBranch_eq_empty_of_notMem hM hout] at hu1B; simp at hu1B
        · rcases hl2 with ⟨hu2r, hy2eq⟩ | hu2B
          · rw [hu2r, hy2eq] at hne_e2; rw [hy2] at hne_e2; exact absurd rfl hne_e2
          · exfalso; rw [hy2] at hout; rw [subBranch_eq_empty_of_notMem hM hout] at hu2B; simp at hu2B
      · have hv_er : v ∈ B₁ ∪ B₂ := by rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
        have her : otherEnd G v y ≠ r := fun h => hout (h.symm ▸ hrT)
        rcases Finset.mem_union.mp hv_er with hv1 | hv2
        · have hnotB : otherEnd G v y ∉ B₁ := fun h => hout (subBranch_subset hM T r s₁ h)
          simp only [c, hvr, hv1, ↓reduceIte]; exact hc1_ext v hv1 y hvy hnotB her hne_e1
        · have hv_not1 : v ∉ B₁ := Finset.disjoint_right.mp hdisj_s hv2
          have hnotB : otherEnd G v y ∉ B₂ := fun h => hout (subBranch_subset hM T r s₂ h)
          simp only [c, hvr, hv_not1, ↓reduceIte]; exact hc2_ext v hv2 y hvy hnotB her hne_e2
  -- Helper: both exits inside one branch `s_both` of r (hanging side `s_hang`)!
  have hboth_r : ∀ (s_both s_hang : V),
      G.Adj r s_both → G.Adj r s_hang → tLen G r s_both = 1 → tLen G r s_hang = 1 → s_both ≠ s_hang →
      (∀ y, G.Adj r y → tLen G r y = 1 → y = s_both ∨ y = s_hang) →
      Disjoint (subBranch G hM T r s_both) (subBranch G hM T r s_hang) →
      T.erase r = subBranch G hM T r s_both ∪ subBranch G hM T r s_hang →
      ((u₁ = r ∧ y₁ = s_both) ∨ u₁ ∈ subBranch G hM T r s_both) →
      ((u₂ = r ∧ y₂ = s_both) ∨ u₂ ∈ subBranch G hM T r s_both) →
      ∃ (x_r : Fin 5) (M0 M1 M2 : Fin 5 → Finset (Fin 5)),
        StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧
        ∀ cr ∈ nonAdjSet x_r, ∀ x ∈ M0 cr, ∀ b₁ ∈ M1 x, ∀ b₂ ∈ M2 x,
          ∃ c : V → Fin 5, c r = cr ∧ ¬ (cycleGraph 5).Adj (c u₁) b₁ ∧ ¬ (cycleGraph 5).Adj (c u₂) b₂ ∧
            (∀ v ∈ T, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∈ T →
              ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
            (∀ v ∈ T, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∉ T →
              (v, y) ≠ (u₁, y₁) → (v, y) ≠ (u₂, y₂) → ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
    intro s_both s_hang hsb hsh htb hth hnes hall1_s hdisj_s hcov_s hl1 hl2
    have hu1B : u₁ ∈ subBranch G hM T r s_both := by
      rcases hl1 with ⟨hu1r, hy1eq⟩ | h
      · exfalso
        have hemp : subBranch G hM T r s_both = ∅ :=
          subBranch_eq_empty_of_notMem hM (by rw [← hy1eq, ← hu1r]; exact hy₁_out)
        rcases hl2 with ⟨hu2r, hy2eq⟩ | hu2B
        · exact hne₁₂ (Prod.ext (hu1r.trans hu2r.symm) (hy1eq.trans hy2eq.symm))
        · rw [hemp] at hu2B; simp at hu2B
      · exact h
    have hu2B : u₂ ∈ subBranch G hM T r s_both := by
      rcases hl2 with ⟨hu2r, hy2eq⟩ | h
      · exfalso
        have hemp : subBranch G hM T r s_both = ∅ :=
          subBranch_eq_empty_of_notMem hM (by rw [← hy2eq, ← hu2r]; exact hy₂_out)
        rw [hemp] at hu1B; simp at hu1B
      · exact h
    have hin : otherEnd G r s_both ∈ T := by
      by_contra hnot; rw [subBranch_eq_empty_of_notMem hM hnot] at hu1B; simp at hu1B
    let Bb := subBranch G hM T r s_both
    let w := otherEnd G r s_both
    let yp := otherPrev G r s_both
    have hw_Bb : w ∈ Bb := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hTVB hrT)) hsb hin
    have hBb_conn := subBranch_conn hM hin
    have hyp_adj : G.Adj w yp := otherDart_adj G hsb
    have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hTVB hrT))) hsb
    have hyp_end : otherEnd G w yp = r := congrArg Prod.fst ho
    have hyp_out : otherEnd G w yp ∉ Bb := hyp_end.symm ▸ not_mem_subBranch_self hM T r s_both
    have h1outB : otherEnd G u₁ y₁ ∉ Bb := fun h => hy₁_out (subBranch_subset hM T r s_both h)
    have h2outB : otherEnd G u₂ y₂ ∉ Bb := fun h => hy₂_out (subBranch_subset hM T r s_both h)
    have hne1p : (u₁, y₁) ≠ (w, yp) := fun heq => by
      have h1 : u₁ = w := congrArg Prod.fst heq; have h2 : y₁ = yp := congrArg Prod.snd heq
      subst h1; subst h2; exact hy₁_out (hyp_end.symm ▸ hrT)
    have hne2p : (u₂, y₂) ≠ (w, yp) := fun heq => by
      have h1 : u₂ = w := congrArg Prod.fst heq; have h2 : y₂ = yp := congrArg Prod.snd heq
      subst h1; subst h2; exact hy₂_out (hyp_end.symm ▸ hrT)
    obtain ⟨M0, M1, M2, hM0, hM1, hM2, hBb_ext⟩ := exists_two_exits_111_subtree hM Bb
      (fun v hv => hT111 v (subBranch_subset_erase hM T r s_both hv)) w hw_Bb hBb_conn yp hyp_adj hyp_out
      u₁ y₁ u₂ y₂ hu1B hy₁_adj h1outB hu2B hy₂_adj h2outB hne1p hne2p hne₁₂ extCol
    obtain ⟨ah, ch, hch_in, hch_out, hch_int, hch_ext⟩ :=
      solve_hanging_subBranch hM hTVB hT111 hrT hsh hth extCol
    refine ⟨ah, M0, M1, M2, hM0, hM1, hM2, fun cr hcr x hx b₁ hb1 b₂ hb2 => ?_⟩
    rw [mem_nonAdjSet] at hcr
    obtain ⟨cb, hcb_p, hcb_e1, hcb_e2, hcb_int, hcb_ext⟩ := hBb_ext cr x b₁ b₂ hx hb1 hb2
    let c : V → Fin 5 := fun v => if v = r then cr else if v ∈ Bb then cb v else ch v
    have hu1_ne : u₁ ≠ r := fun h => not_mem_subBranch_self hM T r s_both (h ▸ hu1B)
    have hu2_ne : u₂ ≠ r := fun h => not_mem_subBranch_self hM T r s_both (h ▸ hu2B)
    have hu1_Bb : u₁ ∈ Bb := hu1B
    have hu2_Bb : u₂ ∈ Bb := hu2B
    refine ⟨c, by simp only [c, ↓reduceIte],
      by simp only [c, hu1_ne, hu1_Bb, ↓reduceIte]; exact hcb_e1,
      by simp only [c, hu2_ne, hu2_Bb, ↓reduceIte]; exact hcb_e2, ?_, ?_⟩
    · intro v hv y hvy hyt1 hend
      by_cases hvr : v = r
      · subst hvr
        have hne_end := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hvy
        rcases hall1_s y hvy hyt1 with hyb | hyh
        · rw [hyb]
          have hwne : w ≠ v := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hsb
          simp only [c, ↓reduceIte, show otherEnd G v s_both = w from rfl, hwne, hw_Bb]; exact hcb_p
        · rw [hyh]
          have hmemh : otherEnd G v s_hang ∈ subBranch G hM T v s_hang :=
            mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hTVB hrT)) hsh (hyh ▸ hend)
          have hnotB : otherEnd G v s_hang ∉ Bb := Finset.disjoint_right.mp hdisj_s hmemh
          simp only [c, ↓reduceIte, hyh ▸ hne_end, hnotB, hch_in (hyh ▸ hend)]
          exact fun h => hcr h.symm
      · have hv_er : v ∈ Bb ∪ subBranch G hM T r s_hang := by
          rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
        rcases Finset.mem_union.mp hv_er with hvb | hvh
        · by_cases her : otherEnd G v y = r
          · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hTVB hrT hsb htb hvb hvy hyt1 her
            simp only [c, hvr, hvb, her, ↓reduceIte]; rw [hvw]; exact fun h => hcb_p h.symm
          · have hmB : otherEnd G v y ∈ Bb := subBranch_stay hM hTVB hvb hvy hyt1 hend her
            simp only [c, hvr, hvb, her, hmB, ↓reduceIte]; exact hcb_int v hvb y hvy hmB
        · have hv_notB : v ∉ Bb := Finset.disjoint_right.mp hdisj_s hvh
          by_cases her : otherEnd G v y = r
          · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hTVB hrT hsh hth hvh hvy hyt1 her
            have hinh : otherEnd G r s_hang ∈ T := hvw ▸ hv
            simp only [c, hvr, hv_notB, her, ↓reduceIte]; rw [hvw, hch_in hinh]; exact hcr
          · have hmh : otherEnd G v y ∈ subBranch G hM T r s_hang := subBranch_stay hM hTVB hvh hvy hyt1 hend her
            have hnotB : otherEnd G v y ∉ Bb := Finset.disjoint_right.mp hdisj_s hmh
            simp only [c, hvr, hv_notB, her, hnotB, ↓reduceIte]; exact hch_int v hvh y hvy hmh
    · intro v hv y hvy hyt1 hout hne_e1 hne_e2
      by_cases hvr : v = r
      · subst hvr
        simp only [c, ↓reduceIte]
        rcases hall1_s y hvy hyt1 with hyb | hyh
        · rw [hyb] at hout; exact absurd hin hout
        · rw [hyh, hch_out (hyh ▸ hout)]; exact fun h => hcr h.symm
      · have hv_er : v ∈ Bb ∪ subBranch G hM T r s_hang := by
          rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
        have her : otherEnd G v y ≠ r := fun h => hout (h.symm ▸ hrT)
        rcases Finset.mem_union.mp hv_er with hvb | hvh
        · have hnotB : otherEnd G v y ∉ Bb := fun h => hout (subBranch_subset hM T r s_both h)
          have hnep : (v, y) ≠ (w, yp) := fun heq => by
            have h1 : v = w := congrArg Prod.fst heq; have h2 : y = yp := congrArg Prod.snd heq
            subst h1; subst h2; exact her hyp_end
          simp only [c, hvr, hvb, ↓reduceIte]; exact hcb_ext v hvb y hvy hnotB hnep hne_e1 hne_e2
        · have hv_notB : v ∉ Bb := Finset.disjoint_right.mp hdisj_s hvh
          have hnotH : otherEnd G v y ∉ subBranch G hM T r s_hang :=
            fun h => hout (subBranch_subset hM T r s_hang h)
          simp only [c, hvr, hv_notB, ↓reduceIte]; exact hch_ext v hvh y hvy hnotH her
  rcases hloc u₁ y₁ hu₁ hy₁_adj hy₁_t1 with hl1_1 | hl1_2 <;>
    rcases hloc u₂ y₂ hu₂ hy₂_adj hy₂_t1 with hl2_1 | hl2_2
  · exact Or.inr (hboth_r d₁ d₂ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hall1_r hdisj hcov hl1_1 hl2_1)
  · exact Or.inl (hsplit_r d₁ d₂ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hall1_r hdisj hcov hl1_1 hl2_2)
  · exact Or.inl (hsplit_r d₂ d₁ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm (fun y hy ht => (hall1_r y hy ht).symm)
      hdisj.symm (by rw [hcov, Finset.union_comm]) hl1_2 hl2_1)
  · exact Or.inr (hboth_r d₂ d₁ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm (fun y hy ht => (hall1_r y hy ht).symm)
      hdisj.symm (by rw [hcov, Finset.union_comm]) hl1_2 hl2_2)

/-! ### Part 2: Three-Exit Theorems (for H5 when all 3 `1`-threads enter the same tree `T`) -/

/-- Convenience proposition: `T` admits a colouring `c` with `cw` on exits `e₁, e₂`,
`cv` on exit `e₃`, and `extCol` on all other non-skipped leaving `1`-threads of `T`. -/
def ValidThreeExitCol {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (skip : V → V → Prop) (u₁ y₁ u₂ y₂ u₃ y₃ : V) (extCol : V → V → Fin 5)
    (cw cv : Fin 5) (c : V → Fin 5) : Prop :=
  ¬ (cycleGraph 5).Adj (c u₁) cw ∧
  ¬ (cycleGraph 5).Adj (c u₂) cw ∧
  ¬ (cycleGraph 5).Adj (c u₃) cv ∧
  (∀ v ∈ T, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∈ T →
    ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
  (∀ v ∈ T, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∉ T →
    ¬ skip v y → (v, y) ≠ (u₁, y₁) → (v, y) ≠ (u₂, y₂) → (v, y) ≠ (u₃, y₃) →
    ¬ (cycleGraph 5).Adj (c v) (extCol v y))

/-- **Three-Exit `(1, 1, 1)`-Subtree Theorem:**
For a `(1, 1, 1)`-subtree `S` with parent `(u₀, y₀)` and 3 distinct exit darts `e₁, e₂` (both
receiving `cw`) and `e₃` (receiving `cv`), EITHER:
- **Topo 1:** `∃ Mr M0 M1 M2 Mv` (all `StrongPath`) such that `x ∈ Mr a, y ∈ M0 x, cw ∈ M1 y ∩ M2 y, cv ∈ Mv x` gives a valid colouring, OR
- **Topo 2:** `∃ Mr M0 Mw1 Mw2 Mv` (all `StrongPath`) such that `x ∈ Mr a, y ∈ M0 x, cw ∈ Mw1 x ∩ Mw2 y, cv ∈ Mv y` gives a valid colouring! -/
theorem exists_three_exits_111_subtree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    (S : Finset V) (hS111 : ∀ v ∈ S, is111 G v)
    (u₀ : V) (hu₀ : u₀ ∈ S) (hSconn : ∀ v ∈ S, ReachInB G hM S u₀ v)
    (y₀ : V) (hy₀_adj : G.Adj u₀ y₀) (hy₀_out : otherEnd G u₀ y₀ ∉ S)
    (u₁ y₁ u₂ y₂ u₃ y₃ : V)
    (hu₁ : u₁ ∈ S) (hy₁_adj : G.Adj u₁ y₁) (hy₁_out : otherEnd G u₁ y₁ ∉ S)
    (hu₂ : u₂ ∈ S) (hy₂_adj : G.Adj u₂ y₂) (hy₂_out : otherEnd G u₂ y₂ ∉ S)
    (hu₃ : u₃ ∈ S) (hy₃_adj : G.Adj u₃ y₃) (hy₃_out : otherEnd G u₃ y₃ ∉ S)
    (hne₁ : (u₁, y₁) ≠ (u₀, y₀)) (hne₂ : (u₂, y₂) ≠ (u₀, y₀)) (hne₃ : (u₃, y₃) ≠ (u₀, y₀))
    (hne₁₂ : (u₁, y₁) ≠ (u₂, y₂)) (hne₁₃ : (u₁, y₁) ≠ (u₃, y₃)) (hne₂₃ : (u₂, y₂) ≠ (u₃, y₃))
    (extCol : V → V → Fin 5) :
    (∃ Mr M0 M1 M2 Mv : Fin 5 → Finset (Fin 5),
      StrongPath Mr ∧ StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧ StrongPath Mv ∧
      ∀ a x y cw cv : Fin 5, x ∈ Mr a → y ∈ M0 x → cw ∈ M1 y ∩ M2 y → cv ∈ Mv x →
        ∃ c : V → Fin 5, ¬ (cycleGraph 5).Adj a (c u₀) ∧
          ValidThreeExitCol G S (fun v z => (v, z) = (u₀, y₀)) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) ∨
    (∃ Mr M0 Mw1 Mw2 Mv : Fin 5 → Finset (Fin 5),
      StrongPath Mr ∧ StrongPath M0 ∧ StrongPath Mw1 ∧ StrongPath Mw2 ∧ StrongPath Mv ∧
      ∀ a x y cw cv : Fin 5, x ∈ Mr a → y ∈ M0 x → cw ∈ Mw1 x ∩ Mw2 y → cv ∈ Mv y →
        ∃ c : V → Fin 5, ¬ (cycleGraph 5).Adj a (c u₀) ∧
          ValidThreeExitCol G S (fun v z => (v, z) = (u₀, y₀)) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S u₀ y₀ with
  | ind n ih =>
    have hSVB : S ⊆ VB G := fun v hv => (mem_VB G).mpr (Or.inr (hS111 v hv))
    have hS111_er : ∀ v ∈ S.erase u₀, is111 G v := fun v hv => hS111 v (Finset.mem_of_mem_erase hv)
    obtain ⟨d₁, d₂, hd1_adj, hd2_adj, hne_d, _, _, hu0_all⟩ :=
      extract_111_children hM (hS111 u₀ hu₀) hy₀_adj
    have hd1_t1 := tLen_eq_one_of_is111 hM (hS111 u₀ hu₀) hd1_adj
    have hd2_t1 := tLen_eq_one_of_is111 hM (hS111 u₀ hu₀) hd2_adj
    have hdisj := subBranch_disjoint hM hSVB hu₀ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d
    have hcov := subBranch_cover hM hSconn fun y hy _ hin => by
      rcases hu0_all y hy with rfl | rfl | rfl
      · exact absurd hin hy₀_out
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hloc : ∀ (ue ye : V), ue ∈ S → G.Adj ue ye → (ue, ye) ≠ (u₀, y₀) →
        ((ue = u₀ ∧ ye = d₁) ∨ ue ∈ subBranch G hM S u₀ d₁) ∨
        ((ue = u₀ ∧ ye = d₂) ∨ ue ∈ subBranch G hM S u₀ d₂) := by
      intro ue ye hue hye hne0
      by_cases h0 : ue = u₀
      · subst h0
        rcases hu0_all ye hye with h | h | h
        · rw [h] at hne0; exact absurd rfl hne0
        · exact Or.inl (Or.inl ⟨rfl, h⟩)
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · have hmem : ue ∈ subBranch G hM S u₀ d₁ ∪ subBranch G hM S u₀ d₂ := by
          rw [← hcov]; exact Finset.mem_erase.mpr ⟨h0, hue⟩
        rcases Finset.mem_union.mp hmem with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
    -- Helper: if two distinct exits both land on side `s`, both MUST be strictly inside `subBranch s`!
    have htwo_in_branch : ∀ {s ua ya ub yb : V},
        otherEnd G ua ya ∉ S → otherEnd G ub yb ∉ S → (ua, ya) ≠ (ub, yb) →
        ((ua = u₀ ∧ ya = s) ∨ ua ∈ subBranch G hM S u₀ s) →
        ((ub = u₀ ∧ yb = s) ∨ ub ∈ subBranch G hM S u₀ s) →
        ua ∈ subBranch G hM S u₀ s ∧ ub ∈ subBranch G hM S u₀ s := by
      intro s ua ya ub yb hoa hob hne ha hb
      refine ⟨?_, ?_⟩
      · rcases ha with ⟨h1, h2⟩ | h
        · exfalso
          have hemp : subBranch G hM S u₀ s = ∅ :=
            subBranch_eq_empty_of_notMem hM (by rw [← h2, ← h1]; exact hoa)
          rcases hb with ⟨h3, h4⟩ | h'
          · exact hne (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
          · rw [hemp] at h'; simp at h'
        · exact h
      · rcases hb with ⟨h3, h4⟩ | h
        · exfalso
          have hemp : subBranch G hM S u₀ s = ∅ :=
            subBranch_eq_empty_of_notMem hM (by rw [← h4, ← h3]; exact hob)
          rcases ha with ⟨h1, h2⟩ | h'
          · exact hne (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
          · rw [hemp] at h'; simp at h'
        · exact h
    -- Helper: glue a 1-exit side `s1` (matrix Ms) and a 2-exit side `s2` (matrices M0, Ma, Mb)!
    -- Given `c_s1` (from solve_one_exit_subBranch) and `c_s2` (from exists_two_exits_111_subtree):
    have hglue_1_2 : ∀ (s1 s2 : V) (ua ya ub yb uc yc : V),
        G.Adj u₀ s1 → G.Adj u₀ s2 → tLen G u₀ s1 = 1 → tLen G u₀ s2 = 1 → s1 ≠ s2 →
        (∀ y, G.Adj u₀ y → y = y₀ ∨ y = s1 ∨ y = s2) →
        Disjoint (subBranch G hM S u₀ s1) (subBranch G hM S u₀ s2) →
        S.erase u₀ = subBranch G hM S u₀ s1 ∪ subBranch G hM S u₀ s2 →
        ua ∈ S → G.Adj ua ya → otherEnd G ua ya ∉ S → (ua, ya) ≠ (u₀, y₀) →
        ub ∈ S → G.Adj ub yb → otherEnd G ub yb ∉ S → (ub, yb) ≠ (u₀, y₀) →
        uc ∈ S → G.Adj uc yc → otherEnd G uc yc ∉ S → (uc, yc) ≠ (u₀, y₀) →
        (ub, yb) ≠ (uc, yc) →
        ((ua = u₀ ∧ ya = s1) ∨ ua ∈ subBranch G hM S u₀ s1) →
        ub ∈ subBranch G hM S u₀ s2 → uc ∈ subBranch G hM S u₀ s2 →
        ∃ Ms M0 Mb Mc : Fin 5 → Finset (Fin 5),
          StrongPath Ms ∧ StrongPath M0 ∧ StrongPath Mb ∧ StrongPath Mc ∧
          ∀ a x y ca cb cc : Fin 5, x ∈ nonAdjSet a → y ∈ M0 x → ca ∈ Ms x → cb ∈ Mb y → cc ∈ Mc y →
            ∃ c : V → Fin 5, ¬ (cycleGraph 5).Adj a (c u₀) ∧
              ¬ (cycleGraph 5).Adj (c ua) ca ∧ ¬ (cycleGraph 5).Adj (c ub) cb ∧ ¬ (cycleGraph 5).Adj (c uc) cc ∧
              (∀ v ∈ S, ∀ z, G.Adj v z → tLen G v z = 1 → otherEnd G v z ∈ S →
                ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v z))) ∧
              (∀ v ∈ S, ∀ z, G.Adj v z → tLen G v z = 1 → otherEnd G v z ∉ S →
                (v, z) ≠ (ua, ya) → (v, z) ≠ (ub, yb) → (v, z) ≠ (uc, yc) → (v, z) ≠ (u₀, y₀) →
                ¬ (cycleGraph 5).Adj (c v) (extCol v z)) := by
      intro s1 s2 ua ya ub yb uc yc hs1 hs2 ht1 ht2 hnes hall_s hdisj_s hcov_s
        hua hya hoa hnea hub hyb hob hneb huc hyc hoc hnec hnebc hla hubB hucB
      have hin2 : otherEnd G u₀ s2 ∈ S := by
        by_contra hnot; rw [subBranch_eq_empty_of_notMem hM hnot] at hubB; simp at hubB
      let B1 := subBranch G hM S u₀ s1
      let B2 := subBranch G hM S u₀ s2
      let w2 := otherEnd G u₀ s2
      let yp2 := otherPrev G u₀ s2
      have hw2_B2 : w2 ∈ B2 := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hs2 hin2
      have hB2_conn := subBranch_conn hM hin2
      have hyp2_adj : G.Adj w2 yp2 := otherDart_adj G hs2
      have ho2 := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB hu₀))) hs2
      have hyp2_end : otherEnd G w2 yp2 = u₀ := congrArg Prod.fst ho2
      have hyp2_out : otherEnd G w2 yp2 ∉ B2 := hyp2_end.symm ▸ not_mem_subBranch_self hM S u₀ s2
      have hob2 : otherEnd G ub yb ∉ B2 := fun h => hob (subBranch_subset hM S u₀ s2 h)
      have hoc2 : otherEnd G uc yc ∉ B2 := fun h => hoc (subBranch_subset hM S u₀ s2 h)
      have hnebp : (ub, yb) ≠ (w2, yp2) := fun heq => by
        have h1 : ub = w2 := congrArg Prod.fst heq; have h2 : yb = yp2 := congrArg Prod.snd heq
        subst h1; subst h2; exact hob (hyp2_end.symm ▸ hu₀)
      have hnecp : (uc, yc) ≠ (w2, yp2) := fun heq => by
        have h1 : uc = w2 := congrArg Prod.fst heq; have h2 : yc = yp2 := congrArg Prod.snd heq
        subst h1; subst h2; exact hoc (hyp2_end.symm ▸ hu₀)
      obtain ⟨Ms, hMs, hMsext⟩ := solve_one_exit_subBranch hM hSVB hS111_er hu₀ hs1 ht1 hya hoa hla extCol
      obtain ⟨M0, Mb, Mc, hM0, hMb, hMc, h2ext⟩ := exists_two_exits_111_subtree hM B2
        (fun v hv => hS111 v (subBranch_subset hM S u₀ s2 hv)) w2 hw2_B2 hB2_conn yp2 hyp2_adj hyp2_out
        ub yb uc yc hubB hyb hob2 hucB hyc hoc2 hnebp hnecp hnebc extCol
      refine ⟨Ms, M0, Mb, Mc, hMs, hM0, hMb, hMc, fun a x y ca cb cc hx hy hca hcb hcc => ?_⟩
      obtain ⟨c1, hc1_p, hc1_0, hc1_b, hc1_int, hc1_ext⟩ := hMsext x ca hca
      obtain ⟨c2, hc2_p, hc2_b, hc2_c, hc2_int, hc2_ext⟩ := h2ext x y cb cc hy hcb hcc
      let c : V → Fin 5 := fun v => if v = u₀ then x else if v ∈ B1 then c1 v else c2 v
      have hub_ne : ub ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s2 (h ▸ hubB)
      have huc_ne : uc ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s2 (h ▸ hucB)
      have hub_not1 : ub ∉ B1 := Finset.disjoint_right.mp hdisj_s hubB
      have huc_not1 : uc ∉ B1 := Finset.disjoint_right.mp hdisj_s hucB
      refine ⟨c, by simp only [c, ↓reduceIte]; exact mem_nonAdjSet.mp hx, ?_,
        by simp only [c, hub_ne, hub_not1, ↓reduceIte]; exact hc2_b,
        by simp only [c, huc_ne, huc_not1, ↓reduceIte]; exact hc2_c, ?_, ?_⟩
      · rcases hla with ⟨hua0, _⟩ | huaB
        · simp only [c, hua0, ↓reduceIte]; exact hc1_0 hua0
        · have hne : ua ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s1 (h ▸ huaB)
          have hmem : ua ∈ B1 := huaB
          simp only [c, hne, hmem, ↓reduceIte]; exact hc1_b huaB
      · intro v hv z hvz hzt1 hend
        by_cases hvu : v = u₀
        · subst hvu
          have hne_end := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hvz
          rcases hall_s z hvz with hz0 | hz1 | hz2
          · rw [hz0] at hend; exact absurd hend hy₀_out
          · rw [hz1]
            have hm1 : otherEnd G v s1 ∈ B1 := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hs1 (hz1 ▸ hend)
            simp only [c, ↓reduceIte, hz1 ▸ hne_end, hm1]; exact hc1_p (hz1 ▸ hend)
          · rw [hz2]
            have hw2ne : w2 ≠ v := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hs2
            have hnot1 : w2 ∉ B1 := Finset.disjoint_right.mp hdisj_s hw2_B2
            simp only [c, ↓reduceIte, show otherEnd G v s2 = w2 from rfl, hw2ne, hnot1]; exact hc2_p
        · have hv_er : v ∈ B1 ∪ B2 := by rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
          rcases Finset.mem_union.mp hv_er with hv1 | hv2
          · by_cases heu : otherEnd G v z = u₀
            · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hSVB hu₀ hs1 ht1 hv1 hvz hzt1 heu
              have hin1 : otherEnd G u₀ s1 ∈ S := hvw ▸ hv
              simp only [c, hvu, hv1, heu, ↓reduceIte]; rw [hvw]; exact fun h => hc1_p hin1 h.symm
            · have hm1 : otherEnd G v z ∈ B1 := subBranch_stay hM hSVB hv1 hvz hzt1 hend heu
              simp only [c, hvu, hv1, heu, hm1, ↓reduceIte]; exact hc1_int v hv1 z hvz hm1
          · have hv_not1 : v ∉ B1 := Finset.disjoint_right.mp hdisj_s hv2
            by_cases heu : otherEnd G v z = u₀
            · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hSVB hu₀ hs2 ht2 hv2 hvz hzt1 heu
              simp only [c, hvu, hv_not1, heu, ↓reduceIte]; rw [hvw]; exact fun h => hc2_p h.symm
            · have hm2 : otherEnd G v z ∈ B2 := subBranch_stay hM hSVB hv2 hvz hzt1 hend heu
              have hnot1 : otherEnd G v z ∉ B1 := Finset.disjoint_right.mp hdisj_s hm2
              simp only [c, hvu, hv_not1, heu, hnot1, ↓reduceIte]; exact hc2_int v hv2 z hvz hm2
      · intro v hv z hvz _ hout hnea' hneb' hnec' hne0'
        by_cases hvu : v = u₀
        · subst hvu
          rcases hall_s z hvz with hz0 | hz1 | hz2
          · rw [hz0] at hne0'; exact absurd rfl hne0'
          · rcases hla with ⟨hua0, hyaeq⟩ | huaB
            · rw [hua0, hyaeq] at hnea'; rw [hz1] at hnea'; exact absurd rfl hnea'
            · exfalso; rw [hz1] at hout; rw [subBranch_eq_empty_of_notMem hM hout] at huaB; simp at huaB
          · rw [hz2] at hout; exact absurd hin2 hout
        · have hv_er : v ∈ B1 ∪ B2 := by rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
          have heu : otherEnd G v z ≠ u₀ := fun h => hout (h.symm ▸ hu₀)
          rcases Finset.mem_union.mp hv_er with hv1 | hv2
          · have hnotB : otherEnd G v z ∉ B1 := fun h => hout (subBranch_subset hM S u₀ s1 h)
            simp only [c, hvu, hv1, ↓reduceIte]; exact hc1_ext v hv1 z hvz hnotB heu hnea'
          · have hv_not1 : v ∉ B1 := Finset.disjoint_right.mp hdisj_s hv2
            have hnotB : otherEnd G v z ∉ B2 := fun h => hout (subBranch_subset hM S u₀ s2 h)
            have hnep : (v, z) ≠ (w2, yp2) := fun heq => by
              have h1 : v = w2 := congrArg Prod.fst heq; have h2 : z = yp2 := congrArg Prod.snd heq
              subst h1; subst h2; exact heu hyp2_end
            simp only [c, hvu, hv_not1, ↓reduceIte]; exact hc2_ext v hv2 z hvz hnotB hnep hneb' hnec'
    -- Helper: ALL THREE exits inside one side `s_all` (hanging side `s_hang`)!
    have hall_one_side : ∀ (s_all s_hang : V),
        G.Adj u₀ s_all → G.Adj u₀ s_hang → tLen G u₀ s_all = 1 → tLen G u₀ s_hang = 1 → s_all ≠ s_hang →
        (∀ y, G.Adj u₀ y → y = y₀ ∨ y = s_all ∨ y = s_hang) →
        Disjoint (subBranch G hM S u₀ s_all) (subBranch G hM S u₀ s_hang) →
        S.erase u₀ = subBranch G hM S u₀ s_all ∪ subBranch G hM S u₀ s_hang →
        u₁ ∈ subBranch G hM S u₀ s_all → u₂ ∈ subBranch G hM S u₀ s_all → u₃ ∈ subBranch G hM S u₀ s_all →
        (∃ Mr M0 M1 M2 Mv : Fin 5 → Finset (Fin 5),
          StrongPath Mr ∧ StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧ StrongPath Mv ∧
          ∀ a x y cw cv : Fin 5, x ∈ Mr a → y ∈ M0 x → cw ∈ M1 y ∩ M2 y → cv ∈ Mv x →
            ∃ c : V → Fin 5, ¬ (cycleGraph 5).Adj a (c u₀) ∧
              ValidThreeExitCol G S (fun v z => (v, z) = (u₀, y₀)) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) ∨
        (∃ Mr M0 Mw1 Mw2 Mv : Fin 5 → Finset (Fin 5),
          StrongPath Mr ∧ StrongPath M0 ∧ StrongPath Mw1 ∧ StrongPath Mw2 ∧ StrongPath Mv ∧
          ∀ a x y cw cv : Fin 5, x ∈ Mr a → y ∈ M0 x → cw ∈ Mw1 x ∩ Mw2 y → cv ∈ Mv y →
            ∃ c : V → Fin 5, ¬ (cycleGraph 5).Adj a (c u₀) ∧
              ValidThreeExitCol G S (fun v z => (v, z) = (u₀, y₀)) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) := by
      intro s_all s_hang hsa hsh hta hth hnes hall_s hdisj_s hcov_s hu1B hu2B hu3B
      have hin : otherEnd G u₀ s_all ∈ S := by
        by_contra hnot; rw [subBranch_eq_empty_of_notMem hM hnot] at hu1B; simp at hu1B
      let Ba := subBranch G hM S u₀ s_all
      let w := otherEnd G u₀ s_all
      let yp := otherPrev G u₀ s_all
      have hw_Ba : w ∈ Ba := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hsa hin
      have hBa_conn := subBranch_conn hM hin
      have hBa_lt : Ba.card < n := by rw [← hcard]; exact subBranch_card_lt hM hu₀ s_all
      have hyp_adj : G.Adj w yp := otherDart_adj G hsa
      have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB hu₀))) hsa
      have hyp_end : otherEnd G w yp = u₀ := congrArg Prod.fst ho
      have hyp_out : otherEnd G w yp ∉ Ba := hyp_end.symm ▸ not_mem_subBranch_self hM S u₀ s_all
      have h1outB : otherEnd G u₁ y₁ ∉ Ba := fun h => hy₁_out (subBranch_subset hM S u₀ s_all h)
      have h2outB : otherEnd G u₂ y₂ ∉ Ba := fun h => hy₂_out (subBranch_subset hM S u₀ s_all h)
      have h3outB : otherEnd G u₃ y₃ ∉ Ba := fun h => hy₃_out (subBranch_subset hM S u₀ s_all h)
      have hne1p : (u₁, y₁) ≠ (w, yp) := fun heq => by
        have h1 : u₁ = w := congrArg Prod.fst heq; have h2 : y₁ = yp := congrArg Prod.snd heq
        subst h1; subst h2; exact hy₁_out (hyp_end.symm ▸ hu₀)
      have hne2p : (u₂, y₂) ≠ (w, yp) := fun heq => by
        have h1 : u₂ = w := congrArg Prod.fst heq; have h2 : y₂ = yp := congrArg Prod.snd heq
        subst h1; subst h2; exact hy₂_out (hyp_end.symm ▸ hu₀)
      have hne3p : (u₃, y₃) ≠ (w, yp) := fun heq => by
        have h1 : u₃ = w := congrArg Prod.fst heq; have h2 : y₃ = yp := congrArg Prod.snd heq
        subst h1; subst h2; exact hy₃_out (hyp_end.symm ▸ hu₀)
      obtain ⟨ah, ch, hch_in, hch_out, hch_int, hch_ext⟩ :=
        solve_hanging_subBranch hM hSVB hS111_er hu₀ hsh hth extCol
      -- Glue helper lifting a ValidThreeExitCol on Ba to S!
      have hlift : ∀ (a c₀ cw cv : Fin 5) (cb : V → Fin 5),
          ¬ (cycleGraph 5).Adj a c₀ → ¬ (cycleGraph 5).Adj ah c₀ →
          ¬ (cycleGraph 5).Adj c₀ (cb w) →
          ValidThreeExitCol G Ba (fun v z => (v, z) = (w, yp)) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv cb →
          ∃ c : V → Fin 5, ¬ (cycleGraph 5).Adj a (c u₀) ∧
            ValidThreeExitCol G S (fun v z => (v, z) = (u₀, y₀)) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c := by
        intro a c₀ cw cv cb hc0a hc0h hcb_p ⟨he1, he2, he3, hcb_int, hcb_ext⟩
        let c : V → Fin 5 := fun v => if v = u₀ then c₀ else if v ∈ Ba then cb v else ch v
        have hu1_ne : u₁ ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s_all (h ▸ hu1B)
        have hu2_ne : u₂ ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s_all (h ▸ hu2B)
        have hu3_ne : u₃ ≠ u₀ := fun h => not_mem_subBranch_self hM S u₀ s_all (h ▸ hu3B)
        have h1Ba : u₁ ∈ Ba := hu1B
        have h2Ba : u₂ ∈ Ba := hu2B
        have h3Ba : u₃ ∈ Ba := hu3B
        refine ⟨c, by simp only [c, ↓reduceIte]; exact hc0a,
          by simp only [c, hu1_ne, h1Ba, ↓reduceIte]; exact he1,
          by simp only [c, hu2_ne, h2Ba, ↓reduceIte]; exact he2,
          by simp only [c, hu3_ne, h3Ba, ↓reduceIte]; exact he3, ?_, ?_⟩
        · intro v hv z hvz hzt1 hend
          by_cases hvu : v = u₀
          · subst hvu
            have hne_end := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hvz
            rcases hall_s z hvz with hz0 | hza | hzh
            · rw [hz0] at hend; exact absurd hend hy₀_out
            · rw [hza]
              have hwne : w ≠ v := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hsa
              simp only [c, ↓reduceIte, show otherEnd G v s_all = w from rfl, hwne, hw_Ba]; exact hcb_p
            · rw [hzh]
              have hmh : otherEnd G v s_hang ∈ subBranch G hM S v s_hang :=
                mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hSVB hu₀)) hsh (hzh ▸ hend)
              have hnotB : otherEnd G v s_hang ∉ Ba := Finset.disjoint_right.mp hdisj_s hmh
              simp only [c, ↓reduceIte, hzh ▸ hne_end, hnotB, hch_in (hzh ▸ hend)]
              exact fun h => hc0h h.symm
          · have hv_er : v ∈ Ba ∪ subBranch G hM S u₀ s_hang := by
              rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
            rcases Finset.mem_union.mp hv_er with hva | hvh
            · by_cases heu : otherEnd G v z = u₀
              · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hSVB hu₀ hsa hta hva hvz hzt1 heu
                simp only [c, hvu, hva, heu, ↓reduceIte]; rw [hvw]; exact fun h => hcb_p h.symm
              · have hmB : otherEnd G v z ∈ Ba := subBranch_stay hM hSVB hva hvz hzt1 hend heu
                simp only [c, hvu, hva, heu, hmB, ↓reduceIte]; exact hcb_int v hva z hvz hzt1 hmB
            · have hv_notB : v ∉ Ba := Finset.disjoint_right.mp hdisj_s hvh
              by_cases heu : otherEnd G v z = u₀
              · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hSVB hu₀ hsh hth hvh hvz hzt1 heu
                have hinh : otherEnd G u₀ s_hang ∈ S := hvw ▸ hv
                simp only [c, hvu, hv_notB, heu, ↓reduceIte]; rw [hvw, hch_in hinh]; exact hc0h
              · have hmh : otherEnd G v z ∈ subBranch G hM S u₀ s_hang := subBranch_stay hM hSVB hvh hvz hzt1 hend heu
                have hnotB : otherEnd G v z ∉ Ba := Finset.disjoint_right.mp hdisj_s hmh
                simp only [c, hvu, hv_notB, heu, hnotB, ↓reduceIte]; exact hch_int v hvh z hvz hmh
        · intro v hv z hvz hzt1 hout hne0' hne1' hne2' hne3'
          by_cases hvu : v = u₀
          · subst hvu
            simp only [c, ↓reduceIte]
            rcases hall_s z hvz with hz0 | hza | hzh
            · rw [hz0] at hne0'; exact absurd rfl hne0'
            · rw [hza] at hout; exact absurd hin hout
            · rw [hzh, hch_out (hzh ▸ hout)]; exact fun h => hc0h h.symm
          · have hv_er : v ∈ Ba ∪ subBranch G hM S u₀ s_hang := by
              rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
            have heu : otherEnd G v z ≠ u₀ := fun h => hout (h.symm ▸ hu₀)
            rcases Finset.mem_union.mp hv_er with hva | hvh
            · have hnotB : otherEnd G v z ∉ Ba := fun h => hout (subBranch_subset hM S u₀ s_all h)
              have hnep : (v, z) ≠ (w, yp) := fun heq => by
                have h1 : v = w := congrArg Prod.fst heq; have h2 : z = yp := congrArg Prod.snd heq
                subst h1; subst h2; exact heu hyp_end
              simp only [c, hvu, hva, ↓reduceIte]
              exact hcb_ext v hva z hvz hzt1 hnotB hnep hne1' hne2' hne3'
            · have hv_notB : v ∉ Ba := Finset.disjoint_right.mp hdisj_s hvh
              have hnotH : otherEnd G v z ∉ subBranch G hM S u₀ s_hang :=
                fun h => hout (subBranch_subset hM S u₀ s_hang h)
              simp only [c, hvu, hv_notB, ↓reduceIte]; exact hch_ext v hvh z hvz hnotH heu
      rcases ih Ba.card hBa_lt Ba (fun v hv => hS111 v (subBranch_subset hM S u₀ s_all hv))
          w hw_Ba hBa_conn yp hyp_adj hyp_out hu1B h1outB hu2B h2outB hu3B h3outB
          hne1p hne2p hne3p rfl with
        ⟨Mr', M0, M1, M2, Mv, hMr', hM0, hM1, hM2, hMv, hext⟩ |
        ⟨Mr', M0, Mw1, Mw2, Mv, hMr', hM0, hMw1, hMw2, hMv, hext⟩
      · left
        refine ⟨fun a => (nonAdjSet a ∩ nonAdjSet ah).biUnion Mr', M0, M1, M2, Mv,
          strongPath_prestep hMr' (by rw [card_nonAdjSet]), hM0, hM1, hM2, hMv,
          fun a x y cw cv hx hy hcw hcv => ?_⟩
        obtain ⟨c₀, hc₀_in, hx'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hc₀a, hc₀h⟩ := Finset.mem_inter.mp hc₀_in
        obtain ⟨cb, hcb_p, hcb_v⟩ := hext c₀ x y cw cv hx' hy hcw hcv
        exact hlift a c₀ cw cv cb (mem_nonAdjSet.mp hc₀a) (mem_nonAdjSet.mp hc₀h) hcb_p hcb_v
      · right
        refine ⟨fun a => (nonAdjSet a ∩ nonAdjSet ah).biUnion Mr', M0, Mw1, Mw2, Mv,
          strongPath_prestep hMr' (by rw [card_nonAdjSet]), hM0, hMw1, hMw2, hMv,
          fun a x y cw cv hx hy hcw hcv => ?_⟩
        obtain ⟨c₀, hc₀_in, hx'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hc₀a, hc₀h⟩ := Finset.mem_inter.mp hc₀_in
        obtain ⟨cb, hcb_p, hcb_v⟩ := hext c₀ x y cw cv hx' hy hcw hcv
        exact hlift a c₀ cw cv cb (mem_nonAdjSet.mp hc₀a) (mem_nonAdjSet.mp hc₀h) hcb_p hcb_v
    -- Dispatch across all 8 side combinations of (e₁, e₂, e₃) ∈ {d₁, d₂}³!
    have hu0_all_sw : ∀ y, G.Adj u₀ y → y = y₀ ∨ y = d₂ ∨ y = d₁ := fun y hy => by
      rcases hu0_all y hy with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
    have hcov_sw : S.erase u₀ = subBranch G hM S u₀ d₂ ∪ subBranch G hM S u₀ d₁ := by
      rw [hcov, Finset.union_comm]
    rcases hloc u₁ y₁ hu₁ hy₁_adj hne₁ with hl1 | hl1 <;>
      rcases hloc u₂ y₂ hu₂ hy₂_adj hne₂ with hl2 | hl2 <;>
        rcases hloc u₃ y₃ hu₃ hy₃_adj hne₃ with hl3 | hl3
    · -- (d₁, d₁, d₁)
      obtain ⟨h1B, h2B⟩ := htwo_in_branch hy₁_out hy₂_out hne₁₂ hl1 hl2
      obtain ⟨_, h3B⟩ := htwo_in_branch hy₁_out hy₃_out hne₁₃ hl1 hl3
      exact hall_one_side d₁ d₂ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hu0_all hdisj hcov h1B h2B h3B
    · -- (d₁, d₁, d₂): e₃ on d₂, (e₁, e₂) on d₁ -> Topo 1!
      obtain ⟨h1B, h2B⟩ := htwo_in_branch hy₁_out hy₂_out hne₁₂ hl1 hl2
      obtain ⟨Mv, M0, M1, M2, hMv, hM0, hM1, hM2, hext⟩ :=
        hglue_1_2 d₂ d₁ u₃ y₃ u₁ y₁ u₂ y₂ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hu0_all_sw hdisj.symm hcov_sw
          hu₃ hy₃_adj hy₃_out hne₃ hu₁ hy₁_adj hy₁_out hne₁ hu₂ hy₂_adj hy₂_out hne₂ hne₁₂ hl3 h1B h2B
      left
      refine ⟨nonAdjSet, M0, M1, M2, Mv, strongPath_nonAdj, hM0, hM1, hM2, hMv,
        fun a x y cw cv hx hy hcw hcv => ?_⟩
      obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
      obtain ⟨c, hcp, hce3, hce1, hce2, hcint, hcext⟩ := hext a x y cv cw cw hx hy hcv hcw1 hcw2
      exact ⟨c, hcp, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout hne0' hne1' hne2' hne3' =>
        hcext v hv z hvz hzt1 hout hne3' hne1' hne2' hne0'⟩
    · -- (d₁, d₂, d₁): e₂ on d₂, (e₁, e₃) on d₁ -> Topo 2!
      obtain ⟨h1B, h3B⟩ := htwo_in_branch hy₁_out hy₃_out hne₁₃ hl1 hl3
      obtain ⟨Mw1, M0, Mw2, Mv, hMw1, hM0, hMw2, hMv, hext⟩ :=
        hglue_1_2 d₂ d₁ u₂ y₂ u₁ y₁ u₃ y₃ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hu0_all_sw hdisj.symm hcov_sw
          hu₂ hy₂_adj hy₂_out hne₂ hu₁ hy₁_adj hy₁_out hne₁ hu₃ hy₃_adj hy₃_out hne₃ hne₁₃ hl2 h1B h3B
      right
      refine ⟨nonAdjSet, M0, Mw1, Mw2, Mv, strongPath_nonAdj, hM0, hMw1, hMw2, hMv,
        fun a x y cw cv hx hy hcw hcv => ?_⟩
      obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
      obtain ⟨c, hcp, hce2, hce1, hce3, hcint, hcext⟩ := hext a x y cw cw cv hx hy hcw1 hcw2 hcv
      exact ⟨c, hcp, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout hne0' hne1' hne2' hne3' =>
        hcext v hv z hvz hzt1 hout hne2' hne1' hne3' hne0'⟩
    · -- (d₁, d₂, d₂): e₁ on d₁, (e₂, e₃) on d₂ -> Topo 2!
      obtain ⟨h2B, h3B⟩ := htwo_in_branch hy₂_out hy₃_out hne₂₃ hl2 hl3
      obtain ⟨Mw1, M0, Mw2, Mv, hMw1, hM0, hMw2, hMv, hext⟩ :=
        hglue_1_2 d₁ d₂ u₁ y₁ u₂ y₂ u₃ y₃ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hu0_all hdisj hcov
          hu₁ hy₁_adj hy₁_out hne₁ hu₂ hy₂_adj hy₂_out hne₂ hu₃ hy₃_adj hy₃_out hne₃ hne₂₃ hl1 h2B h3B
      right
      refine ⟨nonAdjSet, M0, Mw1, Mw2, Mv, strongPath_nonAdj, hM0, hMw1, hMw2, hMv,
        fun a x y cw cv hx hy hcw hcv => ?_⟩
      obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
      obtain ⟨c, hcp, hce1, hce2, hce3, hcint, hcext⟩ := hext a x y cw cw cv hx hy hcw1 hcw2 hcv
      exact ⟨c, hcp, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout hne0' hne1' hne2' hne3' =>
        hcext v hv z hvz hzt1 hout hne1' hne2' hne3' hne0'⟩
    · -- (d₂, d₁, d₁): e₁ on d₂, (e₂, e₃) on d₁ -> Topo 2!
      obtain ⟨h2B, h3B⟩ := htwo_in_branch hy₂_out hy₃_out hne₂₃ hl2 hl3
      obtain ⟨Mw1, M0, Mw2, Mv, hMw1, hM0, hMw2, hMv, hext⟩ :=
        hglue_1_2 d₂ d₁ u₁ y₁ u₂ y₂ u₃ y₃ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hu0_all_sw hdisj.symm hcov_sw
          hu₁ hy₁_adj hy₁_out hne₁ hu₂ hy₂_adj hy₂_out hne₂ hu₃ hy₃_adj hy₃_out hne₃ hne₂₃ hl1 h2B h3B
      right
      refine ⟨nonAdjSet, M0, Mw1, Mw2, Mv, strongPath_nonAdj, hM0, hMw1, hMw2, hMv,
        fun a x y cw cv hx hy hcw hcv => ?_⟩
      obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
      obtain ⟨c, hcp, hce1, hce2, hce3, hcint, hcext⟩ := hext a x y cw cw cv hx hy hcw1 hcw2 hcv
      exact ⟨c, hcp, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout hne0' hne1' hne2' hne3' =>
        hcext v hv z hvz hzt1 hout hne1' hne2' hne3' hne0'⟩
    · -- (d₂, d₁, d₂): e₂ on d₁, (e₁, e₃) on d₂ -> Topo 2!
      obtain ⟨h1B, h3B⟩ := htwo_in_branch hy₁_out hy₃_out hne₁₃ hl1 hl3
      obtain ⟨Mw1, M0, Mw2, Mv, hMw1, hM0, hMw2, hMv, hext⟩ :=
        hglue_1_2 d₁ d₂ u₂ y₂ u₁ y₁ u₃ y₃ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hu0_all hdisj hcov
          hu₂ hy₂_adj hy₂_out hne₂ hu₁ hy₁_adj hy₁_out hne₁ hu₃ hy₃_adj hy₃_out hne₃ hne₁₃ hl2 h1B h3B
      right
      refine ⟨nonAdjSet, M0, Mw1, Mw2, Mv, strongPath_nonAdj, hM0, hMw1, hMw2, hMv,
        fun a x y cw cv hx hy hcw hcv => ?_⟩
      obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
      obtain ⟨c, hcp, hce2, hce1, hce3, hcint, hcext⟩ := hext a x y cw cw cv hx hy hcw1 hcw2 hcv
      exact ⟨c, hcp, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout hne0' hne1' hne2' hne3' =>
        hcext v hv z hvz hzt1 hout hne2' hne1' hne3' hne0'⟩
    · -- (d₂, d₂, d₁): e₃ on d₁, (e₁, e₂) on d₂ -> Topo 1!
      obtain ⟨h1B, h2B⟩ := htwo_in_branch hy₁_out hy₂_out hne₁₂ hl1 hl2
      obtain ⟨Mv, M0, M1, M2, hMv, hM0, hM1, hM2, hext⟩ :=
        hglue_1_2 d₁ d₂ u₃ y₃ u₁ y₁ u₂ y₂ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hu0_all hdisj hcov
          hu₃ hy₃_adj hy₃_out hne₃ hu₁ hy₁_adj hy₁_out hne₁ hu₂ hy₂_adj hy₂_out hne₂ hne₁₂ hl3 h1B h2B
      left
      refine ⟨nonAdjSet, M0, M1, M2, Mv, strongPath_nonAdj, hM0, hM1, hM2, hMv,
        fun a x y cw cv hx hy hcw hcv => ?_⟩
      obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
      obtain ⟨c, hcp, hce3, hce1, hce2, hcint, hcext⟩ := hext a x y cv cw cw hx hy hcv hcw1 hcw2
      exact ⟨c, hcp, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout hne0' hne1' hne2' hne3' =>
        hcext v hv z hvz hzt1 hout hne3' hne1' hne2' hne0'⟩
    · -- (d₂, d₂, d₂)
      obtain ⟨h1B, h2B⟩ := htwo_in_branch hy₁_out hy₂_out hne₁₂ hl1 hl2
      obtain ⟨_, h3B⟩ := htwo_in_branch hy₁_out hy₃_out hne₁₃ hl1 hl3
      exact hall_one_side d₂ d₁ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hu0_all_sw hdisj.symm hcov_sw h1B h2B h3B

/-- **Three-Exit Active Type-B Tree Theorem (`activeTree_three_exits`):**
For an active Type-B tree `T = compB G hM r` (`is211 G r`) and three distinct leaving `1`-thread
darts `e₁, e₂` (both receiving `cw`) and `e₃` (receiving `cv`), ONE of 4 `StrongPath` topologies
holds:
1. Split at `r`, Topo 1 (`e₃` on one side, `e₁, e₂` on the other)
2. Split at `r`, Topo 2 (`e₁` or `e₂` on one side, the other two on the other)
3. All three in one branch of `r`, Topo 1 below `r`
4. All three in one branch of `r`, Topo 2 below `r`. -/
theorem activeTree_three_exits {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {r : V} (hr : is211 G r)
    (u₁ y₁ u₂ y₂ u₃ y₃ : V)
    (hu₁ : u₁ ∈ compB G hM r) (hy₁_adj : G.Adj u₁ y₁) (hy₁_t1 : tLen G u₁ y₁ = 1)
    (hy₁_out : otherEnd G u₁ y₁ ∉ compB G hM r)
    (hu₂ : u₂ ∈ compB G hM r) (hy₂_adj : G.Adj u₂ y₂) (hy₂_t1 : tLen G u₂ y₂ = 1)
    (hy₂_out : otherEnd G u₂ y₂ ∉ compB G hM r)
    (hu₃ : u₃ ∈ compB G hM r) (hy₃_adj : G.Adj u₃ y₃) (hy₃_t1 : tLen G u₃ y₃ = 1)
    (hy₃_out : otherEnd G u₃ y₃ ∉ compB G hM r)
    (hne₁₂ : (u₁, y₁) ≠ (u₂, y₂)) (hne₁₃ : (u₁, y₁) ≠ (u₃, y₃)) (hne₂₃ : (u₂, y₂) ≠ (u₃, y₃))
    (extCol : V → V → Fin 5) :
    (∃ M0 M1 M2 Mv : Fin 5 → Finset (Fin 5),
      StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧ StrongPath Mv ∧
      ∀ cr y cw cv : Fin 5, y ∈ M0 cr → cw ∈ M1 y ∩ M2 y → cv ∈ Mv cr →
        ∃ c : V → Fin 5, c r = cr ∧
          ValidThreeExitCol G (compB G hM r) (fun _ _ => False) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) ∨
    (∃ M0 Mw1 Mw2 Mv : Fin 5 → Finset (Fin 5),
      StrongPath M0 ∧ StrongPath Mw1 ∧ StrongPath Mw2 ∧ StrongPath Mv ∧
      ∀ cr y cw cv : Fin 5, y ∈ M0 cr → cw ∈ Mw1 cr ∩ Mw2 y → cv ∈ Mv y →
        ∃ c : V → Fin 5, c r = cr ∧
          ValidThreeExitCol G (compB G hM r) (fun _ _ => False) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) ∨
    (∃ (x_r : Fin 5) (Mr M0 M1 M2 Mv : Fin 5 → Finset (Fin 5)),
      StrongPath Mr ∧ StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧ StrongPath Mv ∧
      ∀ cr ∈ nonAdjSet x_r, ∀ x ∈ Mr cr, ∀ y ∈ M0 x, ∀ cw ∈ M1 y ∩ M2 y, ∀ cv ∈ Mv x,
        ∃ c : V → Fin 5, c r = cr ∧
          ValidThreeExitCol G (compB G hM r) (fun _ _ => False) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) ∨
    (∃ (x_r : Fin 5) (Mr M0 Mw1 Mw2 Mv : Fin 5 → Finset (Fin 5)),
      StrongPath Mr ∧ StrongPath M0 ∧ StrongPath Mw1 ∧ StrongPath Mw2 ∧ StrongPath Mv ∧
      ∀ cr ∈ nonAdjSet x_r, ∀ x ∈ Mr cr, ∀ y ∈ M0 x, ∀ cw ∈ Mw1 x ∩ Mw2 y, ∀ cv ∈ Mv y,
        ∃ c : V → Fin 5, c r = cr ∧
          ValidThreeExitCol G (compB G hM r) (fun _ _ => False) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) := by
  let T := compB G hM r
  have hrT : r ∈ T := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr))
  have hTVB : T ⊆ VB G := compB_subset_VB G hM r
  have hT111 : ∀ v ∈ T.erase r, is111 G v := fun v hv => activeB_erase_root_111 hM hr hv
  obtain ⟨d₁, d₂, y2t, hd1_adj, hd2_adj, _, hd1_t1, hd2_t1, hy2t_t, hne_d, _, _, hr_all⟩ :=
    extract_211_darts hM hr
  have hall1_r : ∀ y, G.Adj r y → tLen G r y = 1 → y = d₁ ∨ y = d₂ := fun y hy ht1 => by
    rcases hr_all y hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [hy2t_t] at ht1; omega
  have hdisj := subBranch_disjoint hM hTVB hrT hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d
  have hcov := subBranch_cover hM (fun v hv => compB_reachInB hM hrT hv) fun y hy ht1 _ => hall1_r y hy ht1
  have hloc : ∀ (ue ye : V), ue ∈ T → G.Adj ue ye → tLen G ue ye = 1 →
      ((ue = r ∧ ye = d₁) ∨ ue ∈ subBranch G hM T r d₁) ∨
      ((ue = r ∧ ye = d₂) ∨ ue ∈ subBranch G hM T r d₂) := by
    intro ue ye hue hye hyt1
    by_cases h0 : ue = r
    · subst h0
      rcases hall1_r ye hye hyt1 with h | h
      · exact Or.inl (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · have hmem : ue ∈ subBranch G hM T r d₁ ∪ subBranch G hM T r d₂ := by
        rw [← hcov]; exact Finset.mem_erase.mpr ⟨h0, hue⟩
      rcases Finset.mem_union.mp hmem with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  have htwo_in_branch : ∀ {s ua ya ub yb : V},
      otherEnd G ua ya ∉ T → otherEnd G ub yb ∉ T → (ua, ya) ≠ (ub, yb) →
      ((ua = r ∧ ya = s) ∨ ua ∈ subBranch G hM T r s) →
      ((ub = r ∧ yb = s) ∨ ub ∈ subBranch G hM T r s) →
      ua ∈ subBranch G hM T r s ∧ ub ∈ subBranch G hM T r s := by
    intro s ua ya ub yb hoa hob hne ha hb
    refine ⟨?_, ?_⟩
    · rcases ha with ⟨h1, h2⟩ | h
      · exfalso
        have hemp : subBranch G hM T r s = ∅ :=
          subBranch_eq_empty_of_notMem hM (by rw [← h2, ← h1]; exact hoa)
        rcases hb with ⟨h3, h4⟩ | h'
        · exact hne (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
        · rw [hemp] at h'; simp at h'
      · exact h
    · rcases hb with ⟨h3, h4⟩ | h
      · exfalso
        have hemp : subBranch G hM T r s = ∅ :=
          subBranch_eq_empty_of_notMem hM (by rw [← h4, ← h3]; exact hob)
        rcases ha with ⟨h1, h2⟩ | h'
        · exact hne (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
        · rw [hemp] at h'; simp at h'
      · exact h
  -- Glue helper at root `r`: 1 exit on side `s1`, 2 exits inside `subBranch T r s2`!
  have hglue_r : ∀ (s1 s2 ua ya ub yb uc yc : V),
      G.Adj r s1 → G.Adj r s2 → tLen G r s1 = 1 → tLen G r s2 = 1 → s1 ≠ s2 →
      (∀ y, G.Adj r y → tLen G r y = 1 → y = s1 ∨ y = s2) →
      Disjoint (subBranch G hM T r s1) (subBranch G hM T r s2) →
      T.erase r = subBranch G hM T r s1 ∪ subBranch G hM T r s2 →
      ua ∈ T → G.Adj ua ya → otherEnd G ua ya ∉ T →
      ub ∈ T → G.Adj ub yb → otherEnd G ub yb ∉ T →
      uc ∈ T → G.Adj uc yc → otherEnd G uc yc ∉ T →
      (ub, yb) ≠ (uc, yc) →
      ((ua = r ∧ ya = s1) ∨ ua ∈ subBranch G hM T r s1) →
      ub ∈ subBranch G hM T r s2 → uc ∈ subBranch G hM T r s2 →
      ∃ Ms M0 Mb Mc : Fin 5 → Finset (Fin 5),
        StrongPath Ms ∧ StrongPath M0 ∧ StrongPath Mb ∧ StrongPath Mc ∧
        ∀ cr y ca cb cc : Fin 5, y ∈ M0 cr → ca ∈ Ms cr → cb ∈ Mb y → cc ∈ Mc y →
          ∃ c : V → Fin 5, c r = cr ∧
            ¬ (cycleGraph 5).Adj (c ua) ca ∧ ¬ (cycleGraph 5).Adj (c ub) cb ∧ ¬ (cycleGraph 5).Adj (c uc) cc ∧
            (∀ v ∈ T, ∀ z, G.Adj v z → tLen G v z = 1 → otherEnd G v z ∈ T →
              ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v z))) ∧
            (∀ v ∈ T, ∀ z, G.Adj v z → tLen G v z = 1 → otherEnd G v z ∉ T →
              (v, z) ≠ (ua, ya) → (v, z) ≠ (ub, yb) → (v, z) ≠ (uc, yc) →
              ¬ (cycleGraph 5).Adj (c v) (extCol v z)) := by
    intro s1 s2 ua ya ub yb uc yc hs1 hs2 ht1 ht2 hnes hall_s hdisj_s hcov_s
      hua hya hoa hub hyb hob huc hyc hoc hnebc hla hubB hucB
    have hin2 : otherEnd G r s2 ∈ T := by
      by_contra hnot; rw [subBranch_eq_empty_of_notMem hM hnot] at hubB; simp at hubB
    let B1 := subBranch G hM T r s1
    let B2 := subBranch G hM T r s2
    let w2 := otherEnd G r s2
    let yp2 := otherPrev G r s2
    have hw2_B2 : w2 ∈ B2 := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hTVB hrT)) hs2 hin2
    have hB2_conn := subBranch_conn hM hin2
    have hyp2_adj : G.Adj w2 yp2 := otherDart_adj G hs2
    have ho2 := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hTVB hrT))) hs2
    have hyp2_end : otherEnd G w2 yp2 = r := congrArg Prod.fst ho2
    have hyp2_out : otherEnd G w2 yp2 ∉ B2 := hyp2_end.symm ▸ not_mem_subBranch_self hM T r s2
    have hob2 : otherEnd G ub yb ∉ B2 := fun h => hob (subBranch_subset hM T r s2 h)
    have hoc2 : otherEnd G uc yc ∉ B2 := fun h => hoc (subBranch_subset hM T r s2 h)
    have hnebp : (ub, yb) ≠ (w2, yp2) := fun heq => by
      have h1 : ub = w2 := congrArg Prod.fst heq; have h2 : yb = yp2 := congrArg Prod.snd heq
      subst h1; subst h2; exact hob (hyp2_end.symm ▸ hrT)
    have hnecp : (uc, yc) ≠ (w2, yp2) := fun heq => by
      have h1 : uc = w2 := congrArg Prod.fst heq; have h2 : yc = yp2 := congrArg Prod.snd heq
      subst h1; subst h2; exact hoc (hyp2_end.symm ▸ hrT)
    obtain ⟨Ms, hMs, hMsext⟩ := solve_one_exit_subBranch hM hTVB hT111 hrT hs1 ht1 hya hoa hla extCol
    obtain ⟨M0, Mb, Mc, hM0, hMb, hMc, h2ext⟩ := exists_two_exits_111_subtree hM B2
      (fun v hv => hT111 v (subBranch_subset_erase hM T r s2 hv)) w2 hw2_B2 hB2_conn yp2 hyp2_adj hyp2_out
      ub yb uc yc hubB hyb hob2 hucB hyc hoc2 hnebp hnecp hnebc extCol
    refine ⟨Ms, M0, Mb, Mc, hMs, hM0, hMb, hMc, fun cr y ca cb cc hy hca hcb hcc => ?_⟩
    obtain ⟨c1, hc1_p, hc1_0, hc1_b, hc1_int, hc1_ext⟩ := hMsext cr ca hca
    obtain ⟨c2, hc2_p, hc2_b, hc2_c, hc2_int, hc2_ext⟩ := h2ext cr y cb cc hy hcb hcc
    let c : V → Fin 5 := fun v => if v = r then cr else if v ∈ B1 then c1 v else c2 v
    have hub_ne : ub ≠ r := fun h => not_mem_subBranch_self hM T r s2 (h ▸ hubB)
    have huc_ne : uc ≠ r := fun h => not_mem_subBranch_self hM T r s2 (h ▸ hucB)
    have hub_not1 : ub ∉ B1 := Finset.disjoint_right.mp hdisj_s hubB
    have huc_not1 : uc ∉ B1 := Finset.disjoint_right.mp hdisj_s hucB
    refine ⟨c, by simp only [c, ↓reduceIte], ?_,
      by simp only [c, hub_ne, hub_not1, ↓reduceIte]; exact hc2_b,
      by simp only [c, huc_ne, huc_not1, ↓reduceIte]; exact hc2_c, ?_, ?_⟩
    · rcases hla with ⟨huar, _⟩ | huaB
      · simp only [c, huar, ↓reduceIte]; exact hc1_0 huar
      · have hne : ua ≠ r := fun h => not_mem_subBranch_self hM T r s1 (h ▸ huaB)
        have hmem : ua ∈ B1 := huaB
        simp only [c, hne, hmem, ↓reduceIte]; exact hc1_b huaB
    · intro v hv z hvz hzt1 hend
      by_cases hvr : v = r
      · subst hvr
        have hne_end := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hvz
        rcases hall_s z hvz hzt1 with hz1 | hz2
        · rw [hz1]
          have hm1 : otherEnd G v s1 ∈ B1 := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hTVB hrT)) hs1 (hz1 ▸ hend)
          simp only [c, ↓reduceIte, hz1 ▸ hne_end, hm1]; exact hc1_p (hz1 ▸ hend)
        · rw [hz2]
          have hw2ne : w2 ≠ v := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hs2
          have hnot1 : w2 ∉ B1 := Finset.disjoint_right.mp hdisj_s hw2_B2
          simp only [c, ↓reduceIte, show otherEnd G v s2 = w2 from rfl, hw2ne, hnot1]; exact hc2_p
      · have hv_er : v ∈ B1 ∪ B2 := by rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
        rcases Finset.mem_union.mp hv_er with hv1 | hv2
        · by_cases her : otherEnd G v z = r
          · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hTVB hrT hs1 ht1 hv1 hvz hzt1 her
            have hin1 : otherEnd G r s1 ∈ T := hvw ▸ hv
            simp only [c, hvr, hv1, her, ↓reduceIte]; rw [hvw]; exact fun h => hc1_p hin1 h.symm
          · have hm1 : otherEnd G v z ∈ B1 := subBranch_stay hM hTVB hv1 hvz hzt1 hend her
            simp only [c, hvr, hv1, her, hm1, ↓reduceIte]; exact hc1_int v hv1 z hvz hm1
        · have hv_not1 : v ∉ B1 := Finset.disjoint_right.mp hdisj_s hv2
          by_cases her : otherEnd G v z = r
          · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hTVB hrT hs2 ht2 hv2 hvz hzt1 her
            simp only [c, hvr, hv_not1, her, ↓reduceIte]; rw [hvw]; exact fun h => hc2_p h.symm
          · have hm2 : otherEnd G v z ∈ B2 := subBranch_stay hM hTVB hv2 hvz hzt1 hend her
            have hnot1 : otherEnd G v z ∉ B1 := Finset.disjoint_right.mp hdisj_s hm2
            simp only [c, hvr, hv_not1, her, hnot1, ↓reduceIte]; exact hc2_int v hv2 z hvz hm2
    · intro v hv z hvz hzt1 hout hnea' hneb' hnec'
      by_cases hvr : v = r
      · subst hvr
        rcases hall_s z hvz hzt1 with hz1 | hz2
        · rcases hla with ⟨huar, hyaeq⟩ | huaB
          · rw [huar, hyaeq] at hnea'; rw [hz1] at hnea'; exact absurd rfl hnea'
          · exfalso; rw [hz1] at hout; rw [subBranch_eq_empty_of_notMem hM hout] at huaB; simp at huaB
        · rw [hz2] at hout; exact absurd hin2 hout
      · have hv_er : v ∈ B1 ∪ B2 := by rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
        have her : otherEnd G v z ≠ r := fun h => hout (h.symm ▸ hrT)
        rcases Finset.mem_union.mp hv_er with hv1 | hv2
        · have hnotB : otherEnd G v z ∉ B1 := fun h => hout (subBranch_subset hM T r s1 h)
          simp only [c, hvr, hv1, ↓reduceIte]; exact hc1_ext v hv1 z hvz hnotB her hnea'
        · have hv_not1 : v ∉ B1 := Finset.disjoint_right.mp hdisj_s hv2
          have hnotB : otherEnd G v z ∉ B2 := fun h => hout (subBranch_subset hM T r s2 h)
          have hnep : (v, z) ≠ (w2, yp2) := fun heq => by
            have h1 : v = w2 := congrArg Prod.fst heq; have h2 : z = yp2 := congrArg Prod.snd heq
            subst h1; subst h2; exact her hyp2_end
          simp only [c, hvr, hv_not1, ↓reduceIte]; exact hc2_ext v hv2 z hvz hnotB hnep hneb' hnec'
  -- Helper when ALL 3 exits lie in one branch `s_all` of `r`!
  have hall_r : ∀ (s_all s_hang : V),
      G.Adj r s_all → G.Adj r s_hang → tLen G r s_all = 1 → tLen G r s_hang = 1 → s_all ≠ s_hang →
      (∀ y, G.Adj r y → tLen G r y = 1 → y = s_all ∨ y = s_hang) →
      Disjoint (subBranch G hM T r s_all) (subBranch G hM T r s_hang) →
      T.erase r = subBranch G hM T r s_all ∪ subBranch G hM T r s_hang →
      u₁ ∈ subBranch G hM T r s_all → u₂ ∈ subBranch G hM T r s_all → u₃ ∈ subBranch G hM T r s_all →
      (∃ (x_r : Fin 5) (Mr M0 M1 M2 Mv : Fin 5 → Finset (Fin 5)),
        StrongPath Mr ∧ StrongPath M0 ∧ StrongPath M1 ∧ StrongPath M2 ∧ StrongPath Mv ∧
        ∀ cr ∈ nonAdjSet x_r, ∀ x ∈ Mr cr, ∀ y ∈ M0 x, ∀ cw ∈ M1 y ∩ M2 y, ∀ cv ∈ Mv x,
          ∃ c : V → Fin 5, c r = cr ∧
            ValidThreeExitCol G T (fun _ _ => False) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) ∨
      (∃ (x_r : Fin 5) (Mr M0 Mw1 Mw2 Mv : Fin 5 → Finset (Fin 5)),
        StrongPath Mr ∧ StrongPath M0 ∧ StrongPath Mw1 ∧ StrongPath Mw2 ∧ StrongPath Mv ∧
        ∀ cr ∈ nonAdjSet x_r, ∀ x ∈ Mr cr, ∀ y ∈ M0 x, ∀ cw ∈ Mw1 x ∩ Mw2 y, ∀ cv ∈ Mv y,
          ∃ c : V → Fin 5, c r = cr ∧
            ValidThreeExitCol G T (fun _ _ => False) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c) := by
    intro s_all s_hang hsa hsh hta hth hnes hall_s hdisj_s hcov_s hu1B hu2B hu3B
    have hin : otherEnd G r s_all ∈ T := by
      by_contra hnot; rw [subBranch_eq_empty_of_notMem hM hnot] at hu1B; simp at hu1B
    let Ba := subBranch G hM T r s_all
    let w := otherEnd G r s_all
    let yp := otherPrev G r s_all
    have hw_Ba : w ∈ Ba := mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hTVB hrT)) hsa hin
    have hBa_conn := subBranch_conn hM hin
    have hyp_adj : G.Adj w yp := otherDart_adj G hsa
    have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hTVB hrT))) hsa
    have hyp_end : otherEnd G w yp = r := congrArg Prod.fst ho
    have hyp_out : otherEnd G w yp ∉ Ba := hyp_end.symm ▸ not_mem_subBranch_self hM T r s_all
    have h1outB : otherEnd G u₁ y₁ ∉ Ba := fun h => hy₁_out (subBranch_subset hM T r s_all h)
    have h2outB : otherEnd G u₂ y₂ ∉ Ba := fun h => hy₂_out (subBranch_subset hM T r s_all h)
    have h3outB : otherEnd G u₃ y₃ ∉ Ba := fun h => hy₃_out (subBranch_subset hM T r s_all h)
    have hne1p : (u₁, y₁) ≠ (w, yp) := fun heq => by
      have h1 : u₁ = w := congrArg Prod.fst heq; have h2 : y₁ = yp := congrArg Prod.snd heq
      subst h1; subst h2; exact hy₁_out (hyp_end.symm ▸ hrT)
    have hne2p : (u₂, y₂) ≠ (w, yp) := fun heq => by
      have h1 : u₂ = w := congrArg Prod.fst heq; have h2 : y₂ = yp := congrArg Prod.snd heq
      subst h1; subst h2; exact hy₂_out (hyp_end.symm ▸ hrT)
    have hne3p : (u₃, y₃) ≠ (w, yp) := fun heq => by
      have h1 : u₃ = w := congrArg Prod.fst heq; have h2 : y₃ = yp := congrArg Prod.snd heq
      subst h1; subst h2; exact hy₃_out (hyp_end.symm ▸ hrT)
    obtain ⟨ah, ch, hch_in, hch_out, hch_int, hch_ext⟩ :=
      solve_hanging_subBranch hM hTVB hT111 hrT hsh hth extCol
    have hlift : ∀ (cr cw cv : Fin 5) (cb : V → Fin 5),
        ¬ (cycleGraph 5).Adj ah cr → ¬ (cycleGraph 5).Adj cr (cb w) →
        ValidThreeExitCol G Ba (fun v z => (v, z) = (w, yp)) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv cb →
        ∃ c : V → Fin 5, c r = cr ∧
          ValidThreeExitCol G T (fun _ _ => False) u₁ y₁ u₂ y₂ u₃ y₃ extCol cw cv c := by
      intro cr cw cv cb hcrh hcb_p ⟨he1, he2, he3, hcb_int, hcb_ext⟩
      let c : V → Fin 5 := fun v => if v = r then cr else if v ∈ Ba then cb v else ch v
      have hu1_ne : u₁ ≠ r := fun h => not_mem_subBranch_self hM T r s_all (h ▸ hu1B)
      have hu2_ne : u₂ ≠ r := fun h => not_mem_subBranch_self hM T r s_all (h ▸ hu2B)
      have hu3_ne : u₃ ≠ r := fun h => not_mem_subBranch_self hM T r s_all (h ▸ hu3B)
      have h1Ba : u₁ ∈ Ba := hu1B
      have h2Ba : u₂ ∈ Ba := hu2B
      have h3Ba : u₃ ∈ Ba := hu3B
      refine ⟨c, by simp only [c, ↓reduceIte],
        by simp only [c, hu1_ne, h1Ba, ↓reduceIte]; exact he1,
        by simp only [c, hu2_ne, h2Ba, ↓reduceIte]; exact he2,
        by simp only [c, hu3_ne, h3Ba, ↓reduceIte]; exact he3, ?_, ?_⟩
      · intro v hv z hvz hzt1 hend
        by_cases hvr : v = r
        · subst hvr
          have hne_end := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hvz
          rcases hall_s z hvz hzt1 with hza | hzh
          · rw [hza]
            have hwne : w ≠ v := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hsa
            simp only [c, ↓reduceIte, show otherEnd G v s_all = w from rfl, hwne, hw_Ba]; exact hcb_p
          · rw [hzh]
            have hmh : otherEnd G v s_hang ∈ subBranch G hM T v s_hang :=
              mem_subBranch_of_otherEnd hM (VB_subset_V3 G (hTVB hrT)) hsh (hzh ▸ hend)
            have hnotB : otherEnd G v s_hang ∉ Ba := Finset.disjoint_right.mp hdisj_s hmh
            simp only [c, ↓reduceIte, hzh ▸ hne_end, hnotB, hch_in (hzh ▸ hend)]
            exact fun h => hcrh h.symm
        · have hv_er : v ∈ Ba ∪ subBranch G hM T r s_hang := by
            rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
          rcases Finset.mem_union.mp hv_er with hva | hvh
          · by_cases her : otherEnd G v z = r
            · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hTVB hrT hsa hta hva hvz hzt1 her
              simp only [c, hvr, hva, her, ↓reduceIte]; rw [hvw]; exact fun h => hcb_p h.symm
            · have hmB : otherEnd G v z ∈ Ba := subBranch_stay hM hTVB hva hvz hzt1 hend her
              simp only [c, hvr, hva, her, hmB, ↓reduceIte]; exact hcb_int v hva z hvz hzt1 hmB
          · have hv_notB : v ∉ Ba := Finset.disjoint_right.mp hdisj_s hvh
            by_cases her : otherEnd G v z = r
            · obtain ⟨hvw, _⟩ := subBranch_uniq_parent hM hTVB hrT hsh hth hvh hvz hzt1 her
              have hinh : otherEnd G r s_hang ∈ T := hvw ▸ hv
              simp only [c, hvr, hv_notB, her, ↓reduceIte]; rw [hvw, hch_in hinh]; exact hcrh
            · have hmh : otherEnd G v z ∈ subBranch G hM T r s_hang := subBranch_stay hM hTVB hvh hvz hzt1 hend her
              have hnotB : otherEnd G v z ∉ Ba := Finset.disjoint_right.mp hdisj_s hmh
              simp only [c, hvr, hv_notB, her, hnotB, ↓reduceIte]; exact hch_int v hvh z hvz hmh
      · intro v hv z hvz hzt1 hout _ hne1' hne2' hne3'
        by_cases hvr : v = r
        · subst hvr
          simp only [c, ↓reduceIte]
          rcases hall_s z hvz hzt1 with hza | hzh
          · rw [hza] at hout; exact absurd hin hout
          · rw [hzh, hch_out (hzh ▸ hout)]; exact fun h => hcrh h.symm
        · have hv_er : v ∈ Ba ∪ subBranch G hM T r s_hang := by
            rw [← hcov_s]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
          have her : otherEnd G v z ≠ r := fun h => hout (h.symm ▸ hrT)
          rcases Finset.mem_union.mp hv_er with hva | hvh
          · have hnotB : otherEnd G v z ∉ Ba := fun h => hout (subBranch_subset hM T r s_all h)
            have hnep : (v, z) ≠ (w, yp) := fun heq => by
              have h1 : v = w := congrArg Prod.fst heq; have h2 : z = yp := congrArg Prod.snd heq
              subst h1; subst h2; exact her hyp_end
            simp only [c, hvr, hva, ↓reduceIte]
            exact hcb_ext v hva z hvz hzt1 hnotB hnep hne1' hne2' hne3'
          · have hv_notB : v ∉ Ba := Finset.disjoint_right.mp hdisj_s hvh
            have hnotH : otherEnd G v z ∉ subBranch G hM T r s_hang :=
              fun h => hout (subBranch_subset hM T r s_hang h)
            simp only [c, hvr, hv_notB, ↓reduceIte]; exact hch_ext v hvh z hvz hnotH her
    rcases exists_three_exits_111_subtree hM Ba
        (fun v hv => hT111 v (subBranch_subset_erase hM T r s_all hv))
        w hw_Ba hBa_conn yp hyp_adj hyp_out
        u₁ y₁ u₂ y₂ u₃ y₃ hu1B hy₁_adj h1outB hu2B hy₂_adj h2outB hu3B hy₃_adj h3outB
        hne1p hne2p hne3p hne₁₂ hne₁₃ hne₂₃ extCol with
      ⟨Mr, M0, M1, M2, Mv, hMr, hM0, hM1, hM2, hMv, hext⟩ |
      ⟨Mr, M0, Mw1, Mw2, Mv, hMr, hM0, hMw1, hMw2, hMv, hext⟩
    · left
      refine ⟨ah, Mr, M0, M1, M2, Mv, hMr, hM0, hM1, hM2, hMv, fun cr hcr x hx y hy cw hcw cv hcv => ?_⟩
      obtain ⟨cb, hcb_p, hcb_v⟩ := hext cr x y cw cv hx hy hcw hcv
      exact hlift cr cw cv cb (mem_nonAdjSet.mp hcr) hcb_p hcb_v
    · right
      refine ⟨ah, Mr, M0, Mw1, Mw2, Mv, hMr, hM0, hMw1, hMw2, hMv, fun cr hcr x hx y hy cw hcw cv hcv => ?_⟩
      obtain ⟨cb, hcb_p, hcb_v⟩ := hext cr x y cw cv hx hy hcw hcv
      exact hlift cr cw cv cb (mem_nonAdjSet.mp hcr) hcb_p hcb_v
  -- Dispatch all 8 side combinations at `r`!
  have hall1_sw : ∀ y, G.Adj r y → tLen G r y = 1 → y = d₂ ∨ y = d₁ := fun y hy ht => (hall1_r y hy ht).symm
  have hcov_sw : T.erase r = subBranch G hM T r d₂ ∪ subBranch G hM T r d₁ := by
    rw [hcov, Finset.union_comm]
  rcases hloc u₁ y₁ hu₁ hy₁_adj hy₁_t1 with hl1 | hl1 <;>
    rcases hloc u₂ y₂ hu₂ hy₂_adj hy₂_t1 with hl2 | hl2 <;>
      rcases hloc u₃ y₃ hu₃ hy₃_adj hy₃_t1 with hl3 | hl3
  · obtain ⟨h1B, h2B⟩ := htwo_in_branch hy₁_out hy₂_out hne₁₂ hl1 hl2
    obtain ⟨_, h3B⟩ := htwo_in_branch hy₁_out hy₃_out hne₁₃ hl1 hl3
    exact Or.inr (Or.inr (hall_r d₁ d₂ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hall1_r hdisj hcov h1B h2B h3B))
  · obtain ⟨h1B, h2B⟩ := htwo_in_branch hy₁_out hy₂_out hne₁₂ hl1 hl2
    obtain ⟨Mv, M0, M1, M2, hMv, hM0, hM1, hM2, hext⟩ :=
      hglue_r d₂ d₁ u₃ y₃ u₁ y₁ u₂ y₂ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hall1_sw hdisj.symm hcov_sw
        hu₃ hy₃_adj hy₃_out hu₁ hy₁_adj hy₁_out hu₂ hy₂_adj hy₂_out hne₁₂ hl3 h1B h2B
    left
    refine ⟨M0, M1, M2, Mv, hM0, hM1, hM2, hMv, fun cr y cw cv hy hcw hcv => ?_⟩
    obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
    obtain ⟨c, hcr, hce3, hce1, hce2, hcint, hcext⟩ := hext cr y cv cw cw hy hcv hcw1 hcw2
    exact ⟨c, hcr, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout _ hne1' hne2' hne3' =>
      hcext v hv z hvz hzt1 hout hne3' hne1' hne2'⟩
  · obtain ⟨h1B, h3B⟩ := htwo_in_branch hy₁_out hy₃_out hne₁₃ hl1 hl3
    obtain ⟨Mw1, M0, Mw2, Mv, hMw1, hM0, hMw2, hMv, hext⟩ :=
      hglue_r d₂ d₁ u₂ y₂ u₁ y₁ u₃ y₃ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hall1_sw hdisj.symm hcov_sw
        hu₂ hy₂_adj hy₂_out hu₁ hy₁_adj hy₁_out hu₃ hy₃_adj hy₃_out hne₁₃ hl2 h1B h3B
    right; left
    refine ⟨M0, Mw1, Mw2, Mv, hM0, hMw1, hMw2, hMv, fun cr y cw cv hy hcw hcv => ?_⟩
    obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
    obtain ⟨c, hcr, hce2, hce1, hce3, hcint, hcext⟩ := hext cr y cw cw cv hy hcw1 hcw2 hcv
    exact ⟨c, hcr, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout _ hne1' hne2' hne3' =>
      hcext v hv z hvz hzt1 hout hne2' hne1' hne3'⟩
  · obtain ⟨h2B, h3B⟩ := htwo_in_branch hy₂_out hy₃_out hne₂₃ hl2 hl3
    obtain ⟨Mw1, M0, Mw2, Mv, hMw1, hM0, hMw2, hMv, hext⟩ :=
      hglue_r d₁ d₂ u₁ y₁ u₂ y₂ u₃ y₃ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hall1_r hdisj hcov
        hu₁ hy₁_adj hy₁_out hu₂ hy₂_adj hy₂_out hu₃ hy₃_adj hy₃_out hne₂₃ hl1 h2B h3B
    right; left
    refine ⟨M0, Mw1, Mw2, Mv, hM0, hMw1, hMw2, hMv, fun cr y cw cv hy hcw hcv => ?_⟩
    obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
    obtain ⟨c, hcr, hce1, hce2, hce3, hcint, hcext⟩ := hext cr y cw cw cv hy hcw1 hcw2 hcv
    exact ⟨c, hcr, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout _ hne1' hne2' hne3' =>
      hcext v hv z hvz hzt1 hout hne1' hne2' hne3'⟩
  · obtain ⟨h2B, h3B⟩ := htwo_in_branch hy₂_out hy₃_out hne₂₃ hl2 hl3
    obtain ⟨Mw1, M0, Mw2, Mv, hMw1, hM0, hMw2, hMv, hext⟩ :=
      hglue_r d₂ d₁ u₁ y₁ u₂ y₂ u₃ y₃ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hall1_sw hdisj.symm hcov_sw
        hu₁ hy₁_adj hy₁_out hu₂ hy₂_adj hy₂_out hu₃ hy₃_adj hy₃_out hne₂₃ hl1 h2B h3B
    right; left
    refine ⟨M0, Mw1, Mw2, Mv, hM0, hMw1, hMw2, hMv, fun cr y cw cv hy hcw hcv => ?_⟩
    obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
    obtain ⟨c, hcr, hce1, hce2, hce3, hcint, hcext⟩ := hext cr y cw cw cv hy hcw1 hcw2 hcv
    exact ⟨c, hcr, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout _ hne1' hne2' hne3' =>
      hcext v hv z hvz hzt1 hout hne1' hne2' hne3'⟩
  · obtain ⟨h1B, h3B⟩ := htwo_in_branch hy₁_out hy₃_out hne₁₃ hl1 hl3
    obtain ⟨Mw1, M0, Mw2, Mv, hMw1, hM0, hMw2, hMv, hext⟩ :=
      hglue_r d₁ d₂ u₂ y₂ u₁ y₁ u₃ y₃ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hall1_r hdisj hcov
        hu₂ hy₂_adj hy₂_out hu₁ hy₁_adj hy₁_out hu₃ hy₃_adj hy₃_out hne₁₃ hl2 h1B h3B
    right; left
    refine ⟨M0, Mw1, Mw2, Mv, hM0, hMw1, hMw2, hMv, fun cr y cw cv hy hcw hcv => ?_⟩
    obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
    obtain ⟨c, hcr, hce2, hce1, hce3, hcint, hcext⟩ := hext cr y cw cw cv hy hcw1 hcw2 hcv
    exact ⟨c, hcr, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout _ hne1' hne2' hne3' =>
      hcext v hv z hvz hzt1 hout hne2' hne1' hne3'⟩
  · obtain ⟨h1B, h2B⟩ := htwo_in_branch hy₁_out hy₂_out hne₁₂ hl1 hl2
    obtain ⟨Mv, M0, M1, M2, hMv, hM0, hM1, hM2, hext⟩ :=
      hglue_r d₁ d₂ u₃ y₃ u₁ y₁ u₂ y₂ hd1_adj hd2_adj hd1_t1 hd2_t1 hne_d hall1_r hdisj hcov
        hu₃ hy₃_adj hy₃_out hu₁ hy₁_adj hy₁_out hu₂ hy₂_adj hy₂_out hne₁₂ hl3 h1B h2B
    left
    refine ⟨M0, M1, M2, Mv, hM0, hM1, hM2, hMv, fun cr y cw cv hy hcw hcv => ?_⟩
    obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcw
    obtain ⟨c, hcr, hce3, hce1, hce2, hcint, hcext⟩ := hext cr y cv cw cw hy hcv hcw1 hcw2
    exact ⟨c, hcr, hce1, hce2, hce3, hcint, fun v hv z hvz hzt1 hout _ hne1' hne2' hne3' =>
      hcext v hv z hvz hzt1 hout hne3' hne1' hne2'⟩
  · obtain ⟨h1B, h2B⟩ := htwo_in_branch hy₁_out hy₂_out hne₁₂ hl1 hl2
    obtain ⟨_, h3B⟩ := htwo_in_branch hy₁_out hy₃_out hne₁₃ hl1 hl3
    exact Or.inr (Or.inr (hall_r d₂ d₁ hd2_adj hd1_adj hd2_t1 hd1_t1 hne_d.symm hall1_sw hdisj.symm hcov_sw h1B h2B h3B))

end PentagonThreeCycle
