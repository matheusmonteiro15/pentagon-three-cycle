module

public import PentagonThreeCycle.HomC5MultiExit

/-!
# Hub Reductions H1–H6 for the Borodin–Hartke–Ivanova–Kostochka–West Theorem

Proves the six forbidden hub configurations in a minimum counterexample `MinC5 G`:
- `no_H1`: No `(2, 2, 0)`-vertex is `0`-adjacent to a `(2, 2, 0)`-vertex.
- `no_H2`: No `(2, 1, 0)`-vertex is `0`-adjacent to a `(2, 2, 0)`-vertex.
- `no_H3`: No `(2, 0, 0)`-vertex is `0`-adjacent to two vertices each `(2, 2, 0)` or semi-bad `(2, 1, 0)`.
- `no_H4`: No `(2, 1, 0)`-vertex is `0`-adjacent to a semi-bad `(2, 1, 0)`-vertex.
- `no_H5`: No `(1, 1, 0)`-vertex with a heavy `1`-thread is `0`-adjacent to a `(2, 2, 0)` or semi-bad `(2, 1, 0)`-vertex.
- `no_H6`: No `(1, 0, 0)`-vertex with a heavy `1`-thread is `0`-adjacent to two `(2, 2, 0)`-vertices.
-/

@[expose] public section

open SimpleGraph
open scoped Classical

namespace PentagonThreeCycle

/-! ### Part 1: Additional `Fin 5` `StrongPath` Combinatorics -/

/-- If `S` is a `StrongRow` and `(adjImage (S.erase f)).card ≤ 3`, then `S` is one of the two
size-3 rows `nonAdjSet (f + 2)` or `nonAdjSet (f + 3)`. -/
lemma strongRow_adjImage_erase_le_three_cases {S : Finset (Fin 5)} (hS : StrongRow S) (f : Fin 5)
    (hle : (adjImage (S.erase f)).card ≤ 3) :
    S = nonAdjSet (f + 2) ∨ S = nonAdjSet (f + 3) := by
  have hdec : (List.finRange 5).all (fun f =>
      strongRowMasks.all (fun m =>
        !(pop5 (adjImg5 (erase5 m f)) ≤ 3) ||
          (m == nonAdjMask (f + 2)) || (m == nonAdjMask (f + 3)))) = true := by
    decide
  have hf := List.all_eq_true.mp hdec f (List.mem_finRange f)
  have hm := List.all_eq_true.mp hf (toMask S) (toMask_mem_strongRowMasks hS)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le, beq_iff_eq] at hm
  have hcard : pop5 (adjImg5 (erase5 (toMask S) f)) = (adjImage (S.erase f)).card := by
    rw [← card_ofMask, ofMask_adjImg5, ofMask_erase5, ofMask_toMask]
  rcases hm with (hgt | h2) | h3
  · omega
  · left; rw [← ofMask_toMask S, h2, ofMask_nonAdjMask]
  · right; rw [← ofMask_toMask S, h3, ofMask_nonAdjMask]

/-- **Pigeonhole `StrongPath` Lemma:** For any `StrongPath M`, any `f : Fin 5`, and any
`A ⊆ Fin 5` with `3 ≤ A.card`, some `x ∈ A` has `4 ≤ (adjImage ((M x).erase f)).card`. -/
lemma strongPath_exists_adjImage_erase_ge_four {M : Fin 5 → Finset (Fin 5)} (hM : StrongPath M)
    (f : Fin 5) {A : Finset (Fin 5)} (hA : 3 ≤ A.card) :
    ∃ x ∈ A, 4 ≤ (adjImage ((M x).erase f)).card := by
  by_contra hnone
  push Not at hnone
  have hcases : ∀ x ∈ A, M x = nonAdjSet (f + 2) ∨ M x = nonAdjSet (f + 3) := fun x hx =>
    strongRow_adjImage_erase_le_three_cases (hM.1 x) f (by have := hnone x hx; omega)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hrem : 1 ≤ (A \ {a, b}).card := by
    have h1 := Finset.card_sdiff_add_card_inter A {a, b}
    have h2 : (A ∩ {a, b}).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [Finset.card_pair hab])
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hrem
  obtain ⟨hcA, hcnot⟩ := Finset.mem_sdiff.mp hc
  have hac : a ≠ c := fun h => hcnot (by simp [h])
  have hbc : b ≠ c := fun h => hcnot (by simp [h])
  have hpair : ∃ x y : Fin 5, x ≠ y ∧ M x = M y ∧ (M x).card = 3 := by
    rcases hcases a ha with ha2 | ha3 <;> rcases hcases b hb with hb2 | hb3 <;>
      rcases hcases c hcA with hc2 | hc3
    · exact ⟨a, b, hab, ha2.trans hb2.symm, by rw [ha2, card_nonAdjSet]⟩
    · exact ⟨a, b, hab, ha2.trans hb2.symm, by rw [ha2, card_nonAdjSet]⟩
    · exact ⟨a, c, hac, ha2.trans hc2.symm, by rw [ha2, card_nonAdjSet]⟩
    · exact ⟨b, c, hbc, hb3.trans hc3.symm, by rw [hb3, card_nonAdjSet]⟩
    · exact ⟨b, c, hbc, hb2.trans hc2.symm, by rw [hb2, card_nonAdjSet]⟩
    · exact ⟨a, c, hac, ha3.trans hc3.symm, by rw [ha3, card_nonAdjSet]⟩
    · exact ⟨a, b, hab, ha3.trans hb3.symm, by rw [ha3, card_nonAdjSet]⟩
    · exact ⟨a, b, hab, ha3.trans hb3.symm, by rw [ha3, card_nonAdjSet]⟩
  obtain ⟨x, y, hxy, hMeq, hM3⟩ := hpair
  have h4 := hM.2.1 x y hxy
  rw [← hMeq, Finset.union_self] at h4
  omega

/-- For ANY two `StrongRow`s `S1, S2`, at least two colours `cw : Fin 5` have distinct neighbours
`cv1 ∈ S1` and `cv2 ∈ S2`. -/
lemma strongRow_distinct_adj_targets_ge_two {S1 S2 : Finset (Fin 5)}
    (h1 : StrongRow S1) (h2 : StrongRow S2) (fw : Fin 5) :
    ∃ cw : Fin 5, cw ≠ fw ∧ ∃ cv1 ∈ S1, ∃ cv2 ∈ S2,
      cv1 ≠ cv2 ∧ (cycleGraph 5).Adj cw cv1 ∧ (cycleGraph 5).Adj cw cv2 := by
  have hdec : strongRowMasks.all (fun m1 => strongRowMasks.all (fun m2 =>
      (List.finRange 5).all (fun fw =>
        (List.finRange 5).any (fun cw => (cw != fw) &&
          (List.finRange 5).any (fun c1 => bitMem m1 c1 && bitMem (adjMask cw) c1 &&
            (List.finRange 5).any (fun c2 => bitMem m2 c2 && bitMem (adjMask cw) c2 && (c1 != c2))))))) = true := by
    decide
  have hstep := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hdec
    (toMask S1) (toMask_mem_strongRowMasks h1)) (toMask S2) (toMask_mem_strongRowMasks h2))
    fw (List.mem_finRange fw)
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne] at hstep
  obtain ⟨cw, hcw_ne, c1, ⟨⟨hc1m, ha1⟩, c2, ⟨hc2m, ha2⟩, hc12⟩⟩ := hstep
  exact ⟨cw, hcw_ne, c1, (bitMem_toMask S1 c1).mp hc1m, c2, (bitMem_toMask S2 c2).mp hc2m,
    hc12, (bitMem_adjMask cw c1).mp ha1, (bitMem_adjMask cw c2).mp ha2⟩

/-- If `4 ≤ A.card` in `Fin 5`, there exists `z : Fin 5` such that `∀ c, c ≠ z → c ∈ A`. -/
lemma exists_missing_of_card_ge_four {A : Finset (Fin 5)} (hA : 4 ≤ A.card) :
    ∃ z : Fin 5, ∀ c : Fin 5, c ≠ z → c ∈ A := by
  by_cases hu : A = Finset.univ
  · exact ⟨0, fun c _ => hu.symm ▸ Finset.mem_univ c⟩
  · have hne : (Finset.univ \ A).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp; apply hu; ext c; simp only [Finset.mem_univ, iff_true]
      by_contra hnot; exact (Finset.eq_empty_iff_forall_notMem.mp hemp) c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hnot⟩)
    obtain ⟨z, hz⟩ := hne
    have hcard : (Finset.univ \ A).card = 1 := by
      have h1 : (Finset.univ \ A).card = (Finset.univ : Finset (Fin 5)).card - A.card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
      have h2 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
      have hpos : 1 ≤ (Finset.univ \ A).card := Finset.card_pos.mpr ⟨z, hz⟩
      omega
    have hsing : Finset.univ \ A = {z} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
      rw [hw] at hz; rw [Finset.mem_singleton] at hz; subst hz; exact hw
    refine ⟨z, fun c hcz => ?_⟩
    by_contra hnot
    have : c ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hnot⟩
    rw [hsing, Finset.mem_singleton] at this
    exact hcz this

/-- For any `x z : Fin 5`, there exists `cr ∈ nonAdjSet x` such that `cr = z ∨ Adj cr z`.
Consequently, NO colour `cw` in `C_5` has `adjSet cw ⊆ {cr, z}` (since `C_5` is triangle-free). -/
lemma exists_cr_not_dist2 (x z : Fin 5) :
    ∃ cr ∈ nonAdjSet x, ∀ cw : Fin 5, ∃ cv : Fin 5, (cycleGraph 5).Adj cw cv ∧ cv ≠ cr ∧ cv ≠ z := by
  have hdec : (List.finRange 5).all (fun x => (List.finRange 5).all (fun z =>
      (List.finRange 5).any (fun cr => bitMem (nonAdjMask x) cr &&
        (List.finRange 5).all (fun cw =>
          (List.finRange 5).any (fun cv => bitMem (adjMask cw) cv && (cv != cr) && (cv != z)))))) = true := by
    decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec x (List.mem_finRange x)) z (List.mem_finRange z)
  simp only [List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, true_implies,
    Bool.and_eq_true, bne_iff_ne] at h1
  obtain ⟨cr, hcr, hcw⟩ := h1
  refine ⟨cr, by rw [← ofMask_nonAdjMask, mem_ofMask]; exact hcr, fun cw => ?_⟩
  obtain ⟨cv, ⟨hadj, h1⟩, h2⟩ := hcw cw
  exact ⟨cv, (bitMem_adjMask cw cv).mp hadj, h1, h2⟩

/-- Three subsets `A, B, C ⊆ Fin 5` with `|A| ≥ 4, |B| ≥ 4, |C| ≥ 3` have a common element. -/
lemma fin5_three_inter_nonempty {A B C : Finset (Fin 5)}
    (hA : 4 ≤ A.card) (hB : 4 ≤ B.card) (hC : 3 ≤ C.card) :
    ∃ x : Fin 5, x ∈ A ∧ x ∈ B ∧ x ∈ C := by
  have hAB : 3 ≤ (A ∩ B).card := by have := card_inter_ge (A := A) (B := B); omega
  obtain ⟨x, hxAB, hxC⟩ := fin5_inter_nonempty (by omega : 6 ≤ (A ∩ B).card + C.card)
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
  exact ⟨x, hxA, hxB, hxC⟩

/-- For any `S ⊆ Fin 5` with `4 ≤ S.card` and any `c`, there is `cw ∈ nonAdjSet z` (where `z` is
the at-most-1 missing element of `S`) so `adjSet cw ⊆ S`. -/
lemma exists_adjSet_subset_of_card_ge_four {S : Finset (Fin 5)} (hS : 4 ≤ S.card) :
    ∃ A : Finset (Fin 5), 3 ≤ A.card ∧ ∀ cw ∈ A, adjSet cw ⊆ S := by
  obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four hS
  refine ⟨nonAdjSet z, by rw [card_nonAdjSet], fun cw hcw c hc => hz c ?_⟩
  intro hcz; subst hcz
  exact (mem_nonAdjSet.mp hcw) (mem_adjSet.mp hc).symm

/-- For any `A, B ⊆ Fin 5` with `|A| ≥ 3`, `|B| ≥ 4`, and any `cw` with `adjSet cw ⊆ B`,
`adjSet cw` contains a vertex `a ∈ A` and a DIFFERENT vertex `b ∈ B`. -/
lemma adjSet_hit_and_distinct {A B : Finset (Fin 5)} {cw : Fin 5}
    (hA : 4 ≤ A.card) (hsub : adjSet cw ⊆ B) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ (cycleGraph 5).Adj cw a ∧ (cycleGraph 5).Adj cw b := by
  obtain ⟨a, ha_adj, haA⟩ := fin5_inter_nonempty (by rw [card_adjSet]; omega : 6 ≤ (adjSet cw).card + A.card)
  have hrem : 1 ≤ ((adjSet cw).erase a).card := by
    rw [Finset.card_erase_of_mem ha_adj, card_adjSet]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hrem
  obtain ⟨hba, hb_adj⟩ := Finset.mem_erase.mp hb
  exact ⟨a, haA, b, hsub hb_adj, hba.symm, mem_adjSet.mp ha_adj, mem_adjSet.mp hb_adj⟩

/-! ### Part 2: Degree-3 Dart Extraction & Active-Tree Interface Helpers -/

/-- Uniform external-colour lookup relative to `(X, f)`. -/
noncomputable def extF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {X : Finset V} (hX : X ⊆ V3 G)
    (f : G.induce ((Finset.univ \ delSet G X : Finset V) : Set V) →g cycleGraph 5)
    (u y : V) : Fin 5 :=
  if h : u ∈ X ∧ G.Adj u y ∧ otherEnd G u y ∉ X then
    f ⟨otherEnd G u y, hM.mem_sdiff_delSet_of_V3 hX
      ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (hX h.1)) h.2.1).1) h.2.2⟩
  else 0

lemma extF_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {X : Finset V} (hX : X ⊆ V3 G)
    (f : G.induce ((Finset.univ \ delSet G X : Finset V) : Set V) →g cycleGraph 5)
    {u y : V} (hu : u ∈ X) (huy : G.Adj u y) (hout : otherEnd G u y ∉ X) :
    extF hM hX f u y =
      f ⟨otherEnd G u y, hM.mem_sdiff_delSet_of_V3 hX
        ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (hX hu)) huy).1) hout⟩ := by
  unfold extF
  exact dite_eq_left ⟨hu, huy, hout⟩

lemma cnt1_eq_zero_of_is220 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v : V} (hv : is220 G v) :
    cntLen G v 1 = 0 := by
  have hsum := cntLen_sum_eq_deg hM ((mem_V3 G (v := v)).mpr (by have := hv.1; omega))
  have h1 := hv.1; have h2 := hv.2.1; have h3 := hv.2.2; omega

lemma cnt1_eq_zero_of_is200 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v : V} (hv : is200 G v) :
    cntLen G v 1 = 0 := by
  have hsum := cntLen_sum_eq_deg hM ((mem_V3 G (v := v)).mpr (by have := hv.1; omega))
  have h1 := hv.1; have h2 := hv.2.1; have h3 := hv.2.2; omega

lemma cnt2_eq_zero_of_is110 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v : V} (hv : is110 G v) :
    cntLen G v 2 = 0 := by
  have hsum := cntLen_sum_eq_deg hM ((mem_V3 G (v := v)).mpr (by have := hv.1; omega))
  have h1 := hv.1; have h2 := hv.2.1; have h3 := hv.2.2; omega

lemma cnt2_eq_zero_of_is100 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v : V} (hv : is100 G v) :
    cntLen G v 2 = 0 := by
  have hsum := cntLen_sum_eq_deg hM ((mem_V3 G (v := v)).mpr (by have := hv.1; omega))
  have h1 := hv.1; have h2 := hv.2.1; have h3 := hv.2.2; omega

/-- Extract the darts of a `(2, 2, 0)`-vertex. -/
lemma extract_220 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v : V} (hv : is220 G v) :
    ∃ y2a y2b y0 : V,
      G.Adj v y2a ∧ G.Adj v y2b ∧ G.Adj v y0 ∧
      tLen G v y2a = 2 ∧ tLen G v y2b = 2 ∧ tLen G v y0 = 0 ∧
      y2a ≠ y2b ∧ y2a ≠ y0 ∧ y2b ≠ y0 ∧
      ∀ y, G.Adj v y → y = y2a ∨ y = y2b ∨ y = y0 := by
  have hc1 := cnt1_eq_zero_of_is220 hM hv
  obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hv.2.2
  have hy0_m : y0 ∈ (G.neighborFinset v).filter (fun y => tLen G v y = 0) := by rw [hy0_eq]; simp
  obtain ⟨hy0_nb, hy0_t⟩ := Finset.mem_filter.mp hy0_m
  obtain ⟨y2a, y2b, hne2, hy2_eq⟩ := Finset.card_eq_two.mp hv.2.1
  have hya_m : y2a ∈ (G.neighborFinset v).filter (fun y => tLen G v y = 2) := by rw [hy2_eq]; simp
  have hyb_m : y2b ∈ (G.neighborFinset v).filter (fun y => tLen G v y = 2) := by rw [hy2_eq]; simp
  obtain ⟨hya_nb, hya_t⟩ := Finset.mem_filter.mp hya_m
  obtain ⟨hyb_nb, hyb_t⟩ := Finset.mem_filter.mp hyb_m
  refine ⟨y2a, y2b, y0, (G.mem_neighborFinset v _).mp hya_nb, (G.mem_neighborFinset v _).mp hyb_nb,
    (G.mem_neighborFinset v _).mp hy0_nb, hya_t, hyb_t, hy0_t, hne2,
    fun h => by rw [h, hy0_t] at hya_t; omega,
    fun h => by rw [h, hy0_t] at hyb_t; omega, fun y hy => ?_⟩
  have hle := hM.tLen_le_two ((mem_V3 G).mpr (by have := hv.1; omega)) hy
  have hne1 : tLen G v y ≠ 1 := fun ht1 => by
    have hpos : 0 < cntLen G v 1 := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, ht1⟩⟩
    omega
  have : tLen G v y = 2 ∨ tLen G v y = 0 := by omega
  rcases this with h2 | h0
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 2) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h2⟩
    rw [hy2_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 0) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h0⟩
    rw [hy0_eq, Finset.mem_singleton] at hm
    exact Or.inr (Or.inr hm)

/-- Extract the darts of a `(2, 1, 0)`-vertex. -/
lemma extract_210 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v : V} (hv : is210 G v) :
    ∃ y2 y1 y0 : V,
      G.Adj v y2 ∧ G.Adj v y1 ∧ G.Adj v y0 ∧
      tLen G v y2 = 2 ∧ tLen G v y1 = 1 ∧ tLen G v y0 = 0 ∧
      y2 ≠ y1 ∧ y2 ≠ y0 ∧ y1 ≠ y0 ∧
      ∀ y, G.Adj v y → y = y2 ∨ y = y1 ∨ y = y0 := by
  obtain ⟨y2, hy2_eq⟩ := Finset.card_eq_one.mp hv.2.1
  obtain ⟨y1, hy1_eq⟩ := Finset.card_eq_one.mp hv.2.2.1
  obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hv.2.2.2
  obtain ⟨hy2_nb, hy2_t⟩ := Finset.mem_filter.mp (show y2 ∈ _ by rw [hy2_eq]; simp)
  obtain ⟨hy1_nb, hy1_t⟩ := Finset.mem_filter.mp (show y1 ∈ _ by rw [hy1_eq]; simp)
  obtain ⟨hy0_nb, hy0_t⟩ := Finset.mem_filter.mp (show y0 ∈ _ by rw [hy0_eq]; simp)
  refine ⟨y2, y1, y0, (G.mem_neighborFinset v _).mp hy2_nb, (G.mem_neighborFinset v _).mp hy1_nb,
    (G.mem_neighborFinset v _).mp hy0_nb, hy2_t, hy1_t, hy0_t,
    fun h => by rw [h, hy1_t] at hy2_t; omega,
    fun h => by rw [h, hy0_t] at hy2_t; omega,
    fun h => by rw [h, hy0_t] at hy1_t; omega, fun y hy => ?_⟩
  have hle := hM.tLen_le_two ((mem_V3 G).mpr (by have := hv.1; omega)) hy
  have : tLen G v y = 2 ∨ tLen G v y = 1 ∨ tLen G v y = 0 := by omega
  rcases this with h2 | h1 | h0
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 2) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h2⟩
    rw [hy2_eq, Finset.mem_singleton] at hm; exact Or.inl hm
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 1) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h1⟩
    rw [hy1_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inl hm)
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 0) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h0⟩
    rw [hy0_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inr hm)

/-- Extract the darts of a `(2, 0, 0)`-vertex. -/
lemma extract_200 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v : V} (hv : is200 G v) :
    ∃ y2 y0a y0b : V,
      G.Adj v y2 ∧ G.Adj v y0a ∧ G.Adj v y0b ∧
      tLen G v y2 = 2 ∧ tLen G v y0a = 0 ∧ tLen G v y0b = 0 ∧
      y0a ≠ y0b ∧ y2 ≠ y0a ∧ y2 ≠ y0b ∧
      ∀ y, G.Adj v y → y = y2 ∨ y = y0a ∨ y = y0b := by
  have hc1 := cnt1_eq_zero_of_is200 hM hv
  obtain ⟨y2, hy2_eq⟩ := Finset.card_eq_one.mp hv.2.1
  obtain ⟨y0a, y0b, hne0, hy0_eq⟩ := Finset.card_eq_two.mp hv.2.2
  obtain ⟨hy2_nb, hy2_t⟩ := Finset.mem_filter.mp (show y2 ∈ _ by rw [hy2_eq]; simp)
  obtain ⟨hya_nb, hya_t⟩ := Finset.mem_filter.mp (show y0a ∈ _ by rw [hy0_eq]; simp)
  obtain ⟨hyb_nb, hyb_t⟩ := Finset.mem_filter.mp (show y0b ∈ _ by rw [hy0_eq]; simp)
  refine ⟨y2, y0a, y0b, (G.mem_neighborFinset v _).mp hy2_nb, (G.mem_neighborFinset v _).mp hya_nb,
    (G.mem_neighborFinset v _).mp hyb_nb, hy2_t, hya_t, hyb_t, hne0,
    fun h => by rw [h, hya_t] at hy2_t; omega,
    fun h => by rw [h, hyb_t] at hy2_t; omega, fun y hy => ?_⟩
  have hle := hM.tLen_le_two ((mem_V3 G).mpr (by have := hv.1; omega)) hy
  have hne1 : tLen G v y ≠ 1 := fun ht1 => by
    have hpos : 0 < cntLen G v 1 := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, ht1⟩⟩
    omega
  have : tLen G v y = 2 ∨ tLen G v y = 0 := by omega
  rcases this with h2 | h0
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 2) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h2⟩
    rw [hy2_eq, Finset.mem_singleton] at hm; exact Or.inl hm
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 0) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h0⟩
    rw [hy0_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)

/-- Extract the darts of a `(1, 1, 0)`-vertex. -/
lemma extract_110 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v : V} (hv : is110 G v) :
    ∃ y1a y1b y0 : V,
      G.Adj v y1a ∧ G.Adj v y1b ∧ G.Adj v y0 ∧
      tLen G v y1a = 1 ∧ tLen G v y1b = 1 ∧ tLen G v y0 = 0 ∧
      y1a ≠ y1b ∧ y1a ≠ y0 ∧ y1b ≠ y0 ∧
      ∀ y, G.Adj v y → y = y1a ∨ y = y1b ∨ y = y0 := by
  have hc2 := cnt2_eq_zero_of_is110 hM hv
  obtain ⟨y1a, y1b, hne1, hy1_eq⟩ := Finset.card_eq_two.mp hv.2.1
  obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hv.2.2
  obtain ⟨hya_nb, hya_t⟩ := Finset.mem_filter.mp (show y1a ∈ _ by rw [hy1_eq]; simp)
  obtain ⟨hyb_nb, hyb_t⟩ := Finset.mem_filter.mp (show y1b ∈ _ by rw [hy1_eq]; simp)
  obtain ⟨hy0_nb, hy0_t⟩ := Finset.mem_filter.mp (show y0 ∈ _ by rw [hy0_eq]; simp)
  refine ⟨y1a, y1b, y0, (G.mem_neighborFinset v _).mp hya_nb, (G.mem_neighborFinset v _).mp hyb_nb,
    (G.mem_neighborFinset v _).mp hy0_nb, hya_t, hyb_t, hy0_t, hne1,
    fun h => by rw [h, hy0_t] at hya_t; omega,
    fun h => by rw [h, hy0_t] at hyb_t; omega, fun y hy => ?_⟩
  have hle := hM.tLen_le_two ((mem_V3 G).mpr (by have := hv.1; omega)) hy
  have hne2 : tLen G v y ≠ 2 := fun ht2 => by
    have hpos : 0 < cntLen G v 2 := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, ht2⟩⟩
    omega
  have : tLen G v y = 1 ∨ tLen G v y = 0 := by omega
  rcases this with h1 | h0
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 1) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h1⟩
    rw [hy1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 0) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h0⟩
    rw [hy0_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inr hm)

/-- Extract the darts of a `(1, 0, 0)`-vertex. -/
lemma extract_100 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {v : V} (hv : is100 G v) :
    ∃ y1 y0a y0b : V,
      G.Adj v y1 ∧ G.Adj v y0a ∧ G.Adj v y0b ∧
      tLen G v y1 = 1 ∧ tLen G v y0a = 0 ∧ tLen G v y0b = 0 ∧
      y0a ≠ y0b ∧ y1 ≠ y0a ∧ y1 ≠ y0b ∧
      ∀ y, G.Adj v y → y = y1 ∨ y = y0a ∨ y = y0b := by
  have hc2 := cnt2_eq_zero_of_is100 hM hv
  obtain ⟨y1, hy1_eq⟩ := Finset.card_eq_one.mp hv.2.1
  obtain ⟨y0a, y0b, hne0, hy0_eq⟩ := Finset.card_eq_two.mp hv.2.2
  obtain ⟨hy1_nb, hy1_t⟩ := Finset.mem_filter.mp (show y1 ∈ _ by rw [hy1_eq]; simp)
  obtain ⟨hya_nb, hya_t⟩ := Finset.mem_filter.mp (show y0a ∈ _ by rw [hy0_eq]; simp)
  obtain ⟨hyb_nb, hyb_t⟩ := Finset.mem_filter.mp (show y0b ∈ _ by rw [hy0_eq]; simp)
  refine ⟨y1, y0a, y0b, (G.mem_neighborFinset v _).mp hy1_nb, (G.mem_neighborFinset v _).mp hya_nb,
    (G.mem_neighborFinset v _).mp hyb_nb, hy1_t, hya_t, hyb_t, hne0,
    fun h => by rw [h, hya_t] at hy1_t; omega,
    fun h => by rw [h, hyb_t] at hy1_t; omega, fun y hy => ?_⟩
  have hle := hM.tLen_le_two ((mem_V3 G).mpr (by have := hv.1; omega)) hy
  have hne2 : tLen G v y ≠ 2 := fun ht2 => by
    have hpos : 0 < cntLen G v 2 := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, ht2⟩⟩
    omega
  have : tLen G v y = 1 ∨ tLen G v y = 0 := by omega
  rcases this with h1 | h0
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 1) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h1⟩
    rw [hy1_eq, Finset.mem_singleton] at hm; exact Or.inl hm
  · have hm : y ∈ (G.neighborFinset v).filter (fun z => tLen G v z = 0) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, h0⟩
    rw [hy0_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)

/-- No `0`-thread vertex (`cntLen G u 0 > 0`) belongs to `VB G`. -/
lemma not_mem_VB_of_tLen_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y : V}
    (huy : G.Adj u y) (h0 : tLen G u y = 0) : u ∉ VB G := fun huVB => by
  have := tLen_ne_zero_of_mem_VB hM huVB huy; omega

/-- For `r` with `is211 G r` and its unique `2`-thread `y2r`, `otherEnd G r y2r ∉ compB G hM r`. -/
lemma otherEnd_t2_not_mem_compB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {r y2r : V}
    (hr : is211 G r) (hy : G.Adj r y2r) (ht2 : tLen G r y2r = 2) :
    otherEnd G r y2r ∉ compB G hM r := by
  intro hin
  by_cases heq : otherEnd G r y2r = r
  · exact hM.no_loop_thread ((mem_V3 G).mpr (by have := hr.1; omega)) hy heq
  · have h111 := activeB_erase_root_111 hM hr (Finset.mem_erase.mpr ⟨heq, hin⟩)
    have hpr_adj : G.Adj (otherEnd G r y2r) (otherPrev G r y2r) := otherDart_adj G hy
    have hpr_t2 : tLen G (otherEnd G r y2r) (otherPrev G r y2r) = 2 := by
      rw [tLen_otherDart G hM.minDeg_ge_two (by have := hr.1; omega) hy, ht2]
    have h1 := tLen_eq_one_of_is111 hM h111 hpr_adj
    omega

/-- Every dart of a vertex `v ∈ compB G hM r` either has `tLen = 1` or (`v = r` and `y = y2r` with `tLen = 2`). -/
lemma compB_dart_tLen {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {r y2r : V}
    (hr : is211 G r) (hy2 : G.Adj r y2r) (ht2 : tLen G r y2r = 2)
    {v y : V} (hv : v ∈ compB G hM r) (hvy : G.Adj v y) :
    tLen G v y = 1 ∨ (v = r ∧ y = y2r) := by
  by_cases hvr : v = r
  · subst hvr
    have hge1 := tLen_ne_zero_of_mem_VB hM ((mem_VB G).mpr (Or.inl hr)) hvy
    have hle2 := hM.tLen_le_two ((mem_V3 G).mpr (by have := hr.1; omega)) hvy
    by_cases h1 : tLen G v y = 1
    · exact Or.inl h1
    · right
      have ht : tLen G v y = 2 := by omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hr.2.1
      have h1m : y ∈ ({z} : Finset V) := by rw [← hz]; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hvy, ht⟩
      have h2m : y2r ∈ ({z} : Finset V) := by rw [← hz]; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y2r).mpr hy2, ht2⟩
      rw [Finset.mem_singleton] at h1m h2m
      exact ⟨rfl, h1m.trans h2m.symm⟩
  · left
    exact tLen_eq_one_of_is111 hM (activeB_erase_root_111 hM hr (Finset.mem_erase.mpr ⟨hvr, hv⟩)) hvy

/-- Symmetry of `otherEnd` on a `2`-thread dart: if `otherEnd G u y = v` and `v` has a unique
`2`-thread dart `yv` (`cntLen G v 2 = 1`), then `otherPrev G u y = yv` and `otherEnd G v yv = u`. -/
lemma otherEnd_t2_symm_of_cnt1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y v yv : V}
    (hu3 : 3 ≤ G.degree u) (huy : G.Adj u y) (ht2 : tLen G u y = 2) (hend : otherEnd G u y = v)
    (hv_cnt : cntLen G v 2 = 1) (hyv : G.Adj v yv) (hyvt : tLen G v yv = 2) :
    otherPrev G u y = yv ∧ otherEnd G v yv = u := by
  have ho := otherDart_otherDart G hM.minDeg_ge_two hu3 huy
  have hpr_adj : G.Adj v (otherPrev G u y) := hend ▸ otherDart_adj G huy
  have hpr_t2 : tLen G v (otherPrev G u y) = 2 := by
    rw [← hend, tLen_otherDart G hM.minDeg_ge_two hu3 huy, ht2]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hv_cnt
  have h1 : otherPrev G u y ∈ ({z} : Finset V) := by
    rw [← hz]; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hpr_adj, hpr_t2⟩
  have h2 : yv ∈ ({z} : Finset V) := by
    rw [← hz]; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hyv, hyvt⟩
  rw [Finset.mem_singleton] at h1 h2
  have hpr_eq : otherPrev G u y = yv := h1.trans h2.symm
  refine ⟨hpr_eq, ?_⟩
  rw [← hpr_eq, ← hend]
  exact congrArg Prod.fst ho

/-- Symmetry of `otherEnd` on a `1`-thread dart: if `otherEnd G u y = v` and `v` has a unique
`1`-thread dart `yv` (`cntLen G v 1 = 1`), then `(u, y) = otherDart G v yv`. -/
lemma otherDart_t1_eq_of_cnt1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y v yv : V}
    (hu3 : 3 ≤ G.degree u) (huy : G.Adj u y) (ht1 : tLen G u y = 1) (hend : otherEnd G u y = v)
    (hv_cnt : cntLen G v 1 = 1) (hyv : G.Adj v yv) (hyvt : tLen G v yv = 1) :
    (u, y) = otherDart G v yv := by
  have ho := otherDart_otherDart G hM.minDeg_ge_two hu3 huy
  have hpr_adj : G.Adj v (otherPrev G u y) := hend ▸ otherDart_adj G huy
  have hpr_t1 : tLen G v (otherPrev G u y) = 1 := by
    rw [← hend, tLen_otherDart G hM.minDeg_ge_two hu3 huy, ht1]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hv_cnt
  have h1 : otherPrev G u y ∈ ({z} : Finset V) := by
    rw [← hz]; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hpr_adj, hpr_t1⟩
  have h2 : yv ∈ ({z} : Finset V) := by
    rw [← hz]; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hyv, hyvt⟩
  rw [Finset.mem_singleton] at h1 h2
  have hpr_eq : otherPrev G u y = yv := h1.trans h2.symm
  rw [← hpr_eq, ← hend]
  exact ho.symm

/-- For a vertex `v` with `cntLen G v 1 = 0`, no `1`-thread dart `(u, y)` can end at `v`. -/
lemma otherEnd_t1_ne_of_cnt0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y v : V}
    (hu3 : 3 ≤ G.degree u) (huy : G.Adj u y) (ht1 : tLen G u y = 1)
    (hv_cnt : cntLen G v 1 = 0) : otherEnd G u y ≠ v := by
  intro hend
  have hpr_adj : G.Adj v (otherPrev G u y) := hend ▸ otherDart_adj G huy
  have hpr_t1 : tLen G v (otherPrev G u y) = 1 := by
    rw [← hend, tLen_otherDart G hM.minDeg_ge_two hu3 huy, ht1]
  have hpos : 0 < cntLen G v 1 :=
    Finset.card_pos.mpr ⟨otherPrev G u y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hpr_adj, hpr_t1⟩⟩
  omega

/-- For a vertex `v` with `cntLen G v 2 = 0`, no `2`-thread dart `(u, y)` can end at `v`. -/
lemma otherEnd_t2_ne_of_cnt0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y v : V}
    (hu3 : 3 ≤ G.degree u) (huy : G.Adj u y) (ht2 : tLen G u y = 2)
    (hv_cnt : cntLen G v 2 = 0) : otherEnd G u y ≠ v := by
  intro hend
  have hpr_adj : G.Adj v (otherPrev G u y) := hend ▸ otherDart_adj G huy
  have hpr_t2 : tLen G v (otherPrev G u y) = 2 := by
    rw [← hend, tLen_otherDart G hM.minDeg_ge_two hu3 huy, ht2]
  have hpos : 0 < cntLen G v 2 :=
    Finset.card_pos.mpr ⟨otherPrev G u y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hpr_adj, hpr_t2⟩⟩
  omega

/-- For a `1`-thread dart `(u, y)` ending at `v` where `v` has `is110 G v` with `1`-thread darts
`y1a, y1b`, `(u, y)` MUST equal `otherDart G v y1a` or `otherDart G v y1b`. -/
lemma otherDart_t1_eq_of_is110 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y v y1a y1b y0 : V}
    (hu3 : 3 ≤ G.degree u) (huy : G.Adj u y) (ht1 : tLen G u y = 1) (hend : otherEnd G u y = v)
    (hy0t : tLen G v y0 = 0)
    (hall : ∀ z, G.Adj v z → z = y1a ∨ z = y1b ∨ z = y0) :
    (u, y) = otherDart G v y1a ∨ (u, y) = otherDart G v y1b := by
  have ho := otherDart_otherDart G hM.minDeg_ge_two hu3 huy
  have hpr_adj : G.Adj v (otherPrev G u y) := hend ▸ otherDart_adj G huy
  have hpr_t1 : tLen G v (otherPrev G u y) = 1 := by
    rw [← hend, tLen_otherDart G hM.minDeg_ge_two hu3 huy, ht1]
  rcases hall _ hpr_adj with h | h | h
  · left; rw [← h, ← hend]; exact ho.symm
  · right; rw [← h, ← hend]; exact ho.symm
  · rw [h, hy0t] at hpr_t1; omega

/-- If `(w, y)` is a heavy dart (`isActiveB (otherEnd G w y)`), then its reversed dart
`(u_e, y_e) = otherDart G w y` lies in `T = compB G hM r`, is a `1`-thread leaving `T` (if `w ∉ VB G`),
and ends at `w`. -/
lemma heavyDart_exit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w y : V}
    (hw3 : 3 ≤ G.degree w) (hw_notVB : w ∉ VB G) (hh : isHeavyDart G hM w y) :
    ∃ (r : V), is211 G r ∧
      otherEnd G w y ∈ compB G hM r ∧
      G.Adj (otherEnd G w y) (otherPrev G w y) ∧
      tLen G (otherEnd G w y) (otherPrev G w y) = 1 ∧
      otherEnd G (otherEnd G w y) (otherPrev G w y) = w ∧
      w ∉ compB G hM r := by
  obtain ⟨hwy, ht1, hact⟩ := hh
  obtain ⟨hVB, r, hr_mem, hr211⟩ := hact
  have hcomp : compB G hM (otherEnd G w y) = compB G hM r := (compB_eq_of_mem hM hr_mem).symm
  have hue_in : otherEnd G w y ∈ compB G hM r := hcomp ▸ self_mem_compB hM hVB
  have ho := otherDart_otherDart G hM.minDeg_ge_two hw3 hwy
  refine ⟨r, hr211, hue_in, otherDart_adj G hwy, ?_, congrArg Prod.fst ho,
    fun hwT => hw_notVB (compB_subset_VB G hM r hwT)⟩
  rw [tLen_otherDart G hM.minDeg_ge_two hw3 hwy, ht1]

/-! ### Part 3: Hub Reductions H1, H2, H4, H6 -/

/-- **Hub Reduction H1:** No `(2, 2, 0)`-vertex is adjacent (`tLen = 0`) to another `(2, 2, 0)`-vertex. -/
theorem no_H1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v : V}
    (hw : is220 G w) (hv : is220 G v) (hwv : G.Adj w v) : False := by
  have hne : w ≠ v := G.ne_of_adj hwv
  have hX : ({w, v} : Finset V) ⊆ V3 G := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact (mem_V3 G).mpr (by first | (have := hw.1; omega) | (have := hv.1; omega))
  obtain ⟨f⟩ := hM.hom_delSet (X := {w, v}) ⟨w, by simp⟩
  obtain ⟨w2a, w2b, w0, hw2a, hw2b, hw0, hwt2a, hwt2b, hwt0, _, _, _, hw_all⟩ := extract_220 hM hw
  obtain ⟨v2a, v2b, v0, hv2a, hv2b, hv0, hvt2a, hvt2b, hvt0, _, _, _, hv_all⟩ := extract_220 hM hv
  have htwv0 : tLen G w v = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hwv).mpr (by have := hv.1; omega)
  have hw0_eq : w0 = v := by
    rcases hw_all v hwv with h | h | h
    · rw [h, hwt2a] at htwv0; omega
    · rw [h, hwt2b] at htwv0; omega
    · exact h.symm
  have htvw0 : tLen G v w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv.1; omega) hwv.symm).mpr (by have := hw.1; omega)
  have hv0_eq : v0 = w := by
    rcases hv_all w hwv.symm with h | h | h
    · rw [h, hvt2a] at htvw0; omega
    · rw [h, hvt2b] at htvw0; omega
    · exact h.symm
  let ef := extF hM hX f
  let Aw := ((Finset.univ : Finset (Fin 5)).erase (ef w w2a)).erase (ef w w2b)
  let Av := ((Finset.univ : Finset (Fin 5)).erase (ef v v2a)).erase (ef v v2b)
  have hAw : 3 ≤ Aw.card := by
    dsimp only [Aw]
    have h1 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    have h2 := card_erase_ge (A := Finset.univ) (ef w w2a)
    have h3 := card_erase_ge (A := (Finset.univ : Finset (Fin 5)).erase (ef w w2a)) (ef w w2b)
    omega
  have hAv : 3 ≤ Av.card := by
    dsimp only [Av]
    have h1 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    have h2 := card_erase_ge (A := Finset.univ) (ef v v2a)
    have h3 := card_erase_ge (A := (Finset.univ : Finset (Fin 5)).erase (ef v v2a)) (ef v v2b)
    omega
  have h4 := card_adj_image_ge_four hAw
  obtain ⟨cw, hcw, cv, hcv, hadj⟩ := exists_adj_between (by omega : 6 ≤ (adjImage Aw).card + Av.card)
  have hcw_ne_a : cw ≠ ef w w2a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcw).2).1
  have hcw_ne_b : cw ≠ ef w w2b := (Finset.mem_erase.mp hcw).1
  have hcv_ne_a : cv ≠ ef v v2a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcv).2).1
  have hcv_ne_b : cv ≠ ef v v2b := (Finset.mem_erase.mp hcv).1
  have hcwv_ne : cw ≠ cv := (cycleGraph 5).ne_of_adj hadj
  let cX : V → Fin 5 := fun x => if x = w then cw else cv
  refine hM.no_extend_on_X hX f cX ?_ ?_
  · intro u hu y huy hend
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hend
    rcases hu with hu | hu <;> subst u
    · rcases hw_all y huy with hy | hy | hy <;> subst y
      · rcases hend with h | h
        · exact absurd h (hM.no_loop_thread (hX (by simp)) huy)
        · simp only [cX, ↓reduceIte, h, hne.symm, hwt2a, threadCompat]; exact hcwv_ne
      · rcases hend with h | h
        · exact absurd h (hM.no_loop_thread (hX (by simp)) huy)
        · simp only [cX, ↓reduceIte, h, hne.symm, hwt2b, threadCompat]; exact hcwv_ne
      · rw [hw0_eq, htwv0, otherEnd_of_tLen_zero G htwv0]
        simp only [cX, ↓reduceIte, hne.symm, threadCompat]; exact hadj
    · rcases hv_all y huy with hy | hy | hy <;> subst y
      · rcases hend with h | h
        · simp only [cX, ↓reduceIte, h, hne.symm, hvt2a, threadCompat]; exact hcwv_ne.symm
        · exact absurd h (hM.no_loop_thread (hX (by simp)) huy)
      · rcases hend with h | h
        · simp only [cX, ↓reduceIte, h, hne.symm, hvt2b, threadCompat]; exact hcwv_ne.symm
        · exact absurd h (hM.no_loop_thread (hX (by simp)) huy)
      · rw [hv0_eq, htvw0, otherEnd_of_tLen_zero G htvw0]
        simp only [cX, ↓reduceIte, hne.symm, threadCompat]; exact hadj.symm
  · intro u hu y huy hout
    rw [← extF_eq hM hX f hu huy hout]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu <;> subst u
    · simp only [cX, ↓reduceIte]
      rcases hw_all y huy with hy | hy | hy <;> subst y
      · simp only [hwt2a, threadCompat]; exact hcw_ne_a
      · simp only [hwt2b, threadCompat]; exact hcw_ne_b
      · exfalso; apply hout; rw [hw0_eq, otherEnd_of_tLen_zero G htwv0]; simp
    · simp only [cX, hne.symm, ↓reduceIte]
      rcases hv_all y huy with hy | hy | hy <;> subst y
      · simp only [hvt2a, threadCompat]; exact hcv_ne_a
      · simp only [hvt2b, threadCompat]; exact hcv_ne_b
      · exfalso; apply hout; rw [hv0_eq, otherEnd_of_tLen_zero G htvw0]; simp

/-- **Hub Reduction H2:** No `(2, 1, 0)`-vertex is adjacent (`tLen = 0`) to a `(2, 2, 0)`-vertex. -/
theorem no_H2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v : V}
    (hw : is210 G w) (hv : is220 G v) (hwv : G.Adj w v) : False := by
  have hne : w ≠ v := G.ne_of_adj hwv
  have hX : ({w, v} : Finset V) ⊆ V3 G := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact (mem_V3 G).mpr (by first | (have := hw.1; omega) | (have := hv.1; omega))
  obtain ⟨f⟩ := hM.hom_delSet (X := {w, v}) ⟨w, by simp⟩
  obtain ⟨w2, w1, w0, hw2, hw1, hw0, hwt2, hwt1, hwt0, _, _, _, hw_all⟩ := extract_210 hM hw
  obtain ⟨v2a, v2b, v0, hv2a, hv2b, hv0, hvt2a, hvt2b, hvt0, _, _, _, hv_all⟩ := extract_220 hM hv
  have htwv0 : tLen G w v = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hwv).mpr (by have := hv.1; omega)
  have hw0_eq : w0 = v := by
    rcases hw_all v hwv with h | h | h
    · rw [h, hwt2] at htwv0; omega
    · rw [h, hwt1] at htwv0; omega
    · exact h.symm
  have htvw0 : tLen G v w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv.1; omega) hwv.symm).mpr (by have := hw.1; omega)
  have hv0_eq : v0 = w := by
    rcases hv_all w hwv.symm with h | h | h
    · rw [h, hvt2a] at htvw0; omega
    · rw [h, hvt2b] at htvw0; omega
    · exact h.symm
  have hw1_out : otherEnd G w w1 ∉ ({w, v} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hM.no_loop_thread (hX (by simp)) hw1,
      otherEnd_t1_ne_of_cnt0 hM (by have := hw.1; omega) hw1 hwt1 (cnt1_eq_zero_of_is220 hM hv)⟩
  let ef := extF hM hX f
  let Aw := (nonAdjSet (ef w w1)).erase (ef w w2)
  let Av := ((Finset.univ : Finset (Fin 5)).erase (ef v v2a)).erase (ef v v2b)
  have hAw : 2 ≤ Aw.card := by
    dsimp only [Aw]; have h1 := card_nonAdjSet (ef w w1)
    have h2 := card_erase_ge (A := nonAdjSet (ef w w1)) (ef w w2); omega
  have hAv : 3 ≤ Av.card := by
    dsimp only [Av]; have h1 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    have h2 := card_erase_ge (A := Finset.univ) (ef v v2a)
    have h3 := card_erase_ge (A := (Finset.univ : Finset (Fin 5)).erase (ef v v2a)) (ef v v2b); omega
  have h4 := card_adj_image_ge_four hAv
  obtain ⟨cv, hcv, cw, hcw, hadj⟩ := exists_adj_between (by omega : 6 ≤ (adjImage Av).card + Aw.card)
  have hcw_ne2 : cw ≠ ef w w2 := (Finset.mem_erase.mp hcw).1
  have hcw_na1 : ¬ (cycleGraph 5).Adj cw (ef w w1) := fun h =>
    (mem_nonAdjSet.mp (Finset.mem_erase.mp hcw).2) h.symm
  have hcv_ne_a : cv ≠ ef v v2a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcv).2).1
  have hcv_ne_b : cv ≠ ef v v2b := (Finset.mem_erase.mp hcv).1
  have hcwv_ne : cw ≠ cv := (cycleGraph 5).ne_of_adj hadj.symm
  let cX : V → Fin 5 := fun x => if x = w then cw else cv
  refine hM.no_extend_on_X hX f cX ?_ ?_
  · intro u hu y huy hend
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hend
    rcases hu with hu | hu <;> subst u
    · rcases hw_all y huy with hy | hy | hy <;> subst y
      · rcases hend with h | h
        · exact absurd h (hM.no_loop_thread (hX (by simp)) huy)
        · simp only [cX, ↓reduceIte, h, hne.symm, hwt2, threadCompat]; exact hcwv_ne
      · exact absurd (by simp [hend] : otherEnd G w w1 ∈ ({w, v} : Finset V)) hw1_out
      · rw [hw0_eq, htwv0, otherEnd_of_tLen_zero G htwv0]
        simp only [cX, ↓reduceIte, hne.symm, threadCompat]; exact hadj.symm
    · rcases hv_all y huy with hy | hy | hy <;> subst y
      · rcases hend with h | h
        · simp only [cX, ↓reduceIte, h, hne.symm, hvt2a, threadCompat]; exact hcwv_ne.symm
        · exact absurd h (hM.no_loop_thread (hX (by simp)) huy)
      · rcases hend with h | h
        · simp only [cX, ↓reduceIte, h, hne.symm, hvt2b, threadCompat]; exact hcwv_ne.symm
        · exact absurd h (hM.no_loop_thread (hX (by simp)) huy)
      · rw [hv0_eq, htvw0, otherEnd_of_tLen_zero G htvw0]
        simp only [cX, ↓reduceIte, hne.symm, threadCompat]; exact hadj
  · intro u hu y huy hout
    rw [← extF_eq hM hX f hu huy hout]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu <;> subst u
    · simp only [cX, ↓reduceIte]
      rcases hw_all y huy with hy | hy | hy <;> subst y
      · simp only [hwt2, threadCompat]; exact hcw_ne2
      · simp only [hwt1, threadCompat]; exact hcw_na1
      · exfalso; apply hout; rw [hw0_eq, otherEnd_of_tLen_zero G htwv0]; simp
    · simp only [cX, hne.symm, ↓reduceIte]
      rcases hv_all y huy with hy | hy | hy <;> subst y
      · simp only [hvt2a, threadCompat]; exact hcv_ne_a
      · simp only [hvt2b, threadCompat]; exact hcv_ne_b
      · exfalso; apply hout; rw [hv0_eq, otherEnd_of_tLen_zero G htvw0]; simp

/-- **Hub Reduction H4:** No `(2, 1, 0)`-vertex is adjacent (`tLen = 0`) to a semi-bad `(2, 1, 0)`-vertex. -/
theorem no_H4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v : V}
    (hw : is210 G w) (hv : isSemiBad210 G hM v) (hwv : G.Adj w v) : False := by
  have hne : w ≠ v := G.ne_of_adj hwv
  obtain ⟨w2, w1, w0, hw2, hw1, hw0, hwt2, hwt1, hwt0, _, _, _, hw_all⟩ := extract_210 hM hw
  obtain ⟨v2, v1, v0, hv2, hv1, hv0, hvt2, hvt1, hvt0, _, _, _, hv_all⟩ := extract_210 hM hv.1
  have htwv0 : tLen G w v = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hwv).mpr (by have := hv.1.1; omega)
  have htvw0 : tLen G v w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv.1.1; omega) hwv.symm).mpr (by have := hw.1; omega)
  have hw0_eq : w0 = v := by
    rcases hw_all v hwv with h | h | h
    · rw [h, hwt2] at htwv0; omega
    · rw [h, hwt1] at htwv0; omega
    · exact h.symm
  have hv0_eq : v0 = w := by
    rcases hv_all w hwv.symm with h | h | h
    · rw [h, hvt2] at htvw0; omega
    · rw [h, hvt1] at htvw0; omega
    · exact h.symm
  have hw_notVB : w ∉ VB G := not_mem_VB_of_tLen_zero hM hwv htwv0
  have hv_notVB : v ∉ VB G := not_mem_VB_of_tLen_zero hM hwv.symm htvw0
  -- v1 MUST be the heavy dart of v!
  have hv1_heavy : isHeavyDart G hM v v1 := by
    obtain ⟨yh, hyh⟩ := hv.2
    rcases hv_all yh hyh.1 with rfl | rfl | rfl
    · have := hyh.2.1; omega
    · exact hyh
    · have := hyh.2.1; omega
  obtain ⟨r, hr211, huev_in, hyev_adj, hyev_t1, hyev_end, hv_notT⟩ :=
    heavyDart_exit hM (by have := hv.1.1; omega) hv_notVB hv1_heavy
  let T := compB G hM r
  let uv := otherEnd G v v1
  let yv := otherPrev G v v1
  have hw_notT : w ∉ T := fun h => hw_notVB (compB_subset_VB G hM r h)
  obtain ⟨_, _, y2r, _, _, hy2r, _, _, hy2r_t, _, _, _, _⟩ := extract_211_darts hM hr211
  have hrT : r ∈ T := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr211))
  have hy2r_notT : otherEnd G r y2r ∉ T := otherEnd_t2_not_mem_compB hM hr211 hy2r hy2r_t
  -- Set X = insert w (insert v T)
  let X : Finset V := insert w (insert v T)
  have hX : X ⊆ V3 G := by
    intro x hx
    simp only [X, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxT
    · exact (mem_V3 G).mpr (by have := hw.1; omega)
    · exact (mem_V3 G).mpr (by have := hv.1.1; omega)
    · exact VB_subset_V3 G (compB_subset_VB G hM r hxT)
  obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨w, by simp [X]⟩
  let ef := extF hM hX f
  -- No 1-thread between w and v (by no_1thread_of_adj)!
  have hw1_nev : otherEnd G w w1 ≠ v := fun h =>
    hM.no_1thread_of_adj ((mem_V3 G).mpr (by have := hw.1; omega)) hw1 hwt1 (h.symm ▸ hwv)
  have hw1_new : otherEnd G w w1 ≠ w := hM.no_loop_thread (hX (by simp [X])) hw1
  -- Glue helper: given cw, cv, cT (colouring of T), verify no_extend_on_X!
  have hglue : ∀ (cw cv : Fin 5) (cT : V → Fin 5),
      (cycleGraph 5).Adj cw cv →
      (otherEnd G w w2 ∉ X → cw ≠ ef w w2) →
      (otherEnd G w w2 = r → cw ≠ cT r) →
      (otherEnd G v v2 ∉ X → cv ≠ ef v v2) →
      (otherEnd G v v2 = r → cv ≠ cT r) →
      (otherEnd G r y2r ∉ X → cT r ≠ ef r y2r) →
      (otherEnd G r y2r = w → cT r ≠ cw) →
      (otherEnd G r y2r = v → cT r ≠ cv) →
      (otherEnd G w w1 ∉ T → ¬ (cycleGraph 5).Adj cw (ef w w1)) →
      (otherEnd G w w1 ∈ T → ¬ (cycleGraph 5).Adj (cT (otherEnd G w w1)) cw) →
      ¬ (cycleGraph 5).Adj (cT uv) cv →
      (∀ u ∈ T, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∈ T →
        ¬ (cycleGraph 5).Adj (cT u) (cT (otherEnd G u y))) →
      (∀ u ∈ T, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T →
        (u, y) ≠ (uv, yv) →
        (otherEnd G w w1 ∈ T → (u, y) ≠ (otherEnd G w w1, otherPrev G w w1)) →
        ¬ (cycleGraph 5).Adj (cT u) (ef u y)) →
      False := by
    intro cw cv cT hadj hw2_ext hw2_r hv2_ext hv2_r hr2_ext hr2_w hr2_v
      hw1_ext hw1_in hv1_in hT_int hT_ext
    let cX : V → Fin 5 := fun x => if x = w then cw else if x = v then cv else cT x
    have hcwv_ne : cw ≠ cv := (cycleGraph 5).ne_of_adj hadj
    have hT_cX : ∀ u ∈ T, cX u = cT u := fun u hu => by
      have huw : u ≠ w := fun h => hw_notT (h ▸ hu)
      have huv : u ≠ v := fun h => hv_notT (h ▸ hu)
      simp only [cX, huw, huv, ↓reduceIte]
    have h2_inT_eq_r : ∀ (a y : V), 3 ≤ G.degree a → G.Adj a y → tLen G a y = 2 →
        otherEnd G a y ∈ T → otherEnd G a y = r := by
      intro a y ha3 hay ht2 hin
      by_contra hner
      have h111 := activeB_erase_root_111 hM hr211 (Finset.mem_erase.mpr ⟨hner, hin⟩)
      have hpr_adj : G.Adj (otherEnd G a y) (otherPrev G a y) := otherDart_adj G hay
      have hpr_t2 : tLen G (otherEnd G a y) (otherPrev G a y) = 2 := by
        rw [tLen_otherDart G hM.minDeg_ge_two ha3 hay, ht2]
      have := tLen_eq_one_of_is111 hM h111 hpr_adj; omega
    refine hM.no_extend_on_X hX f cX ?_ ?_
    · intro u hu y huy hend
      simp only [X, Finset.mem_insert] at hu
      rcases hu with hu | hu | huT
      · subst u
        rcases hw_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, ↓reduceIte, hwt2, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | hT
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · simp only [h, hne.symm, ↓reduceIte]; exact hcwv_ne
          · have her := h2_inT_eq_r w w2 (by have := hw.1; omega) huy hwt2 hT
            rw [her, show (if r = w then cw else if r = v then cv else cT r) = cT r from hT_cX r hrT]
            exact hw2_r her
        · simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | hT
          · exact absurd h hw1_new
          · exact absurd h hw1_nev
          · simp only [cX, ↓reduceIte, hwt1, threadCompat]
            rw [show (if otherEnd G w w1 = w then cw else if otherEnd G w w1 = v then cv else cT (otherEnd G w w1)) =
              cT (otherEnd G w w1) from hT_cX _ hT]
            exact fun h => hw1_in hT h.symm
        · rw [hw0_eq, htwv0, otherEnd_of_tLen_zero G htwv0]
          simp only [cX, ↓reduceIte, hne.symm, threadCompat]; exact hadj
      · subst u
        rcases hv_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, hne.symm, ↓reduceIte, hvt2, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | hT
          · simp only [h, ↓reduceIte]; exact hcwv_ne.symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · have her := h2_inT_eq_r v v2 (by have := hv.1.1; omega) huy hvt2 hT
            rw [her, show (if r = w then cw else if r = v then cv else cT r) = cT r from hT_cX r hrT]
            exact hv2_r her
        · simp only [cX, hne.symm, ↓reduceIte, hvt1, threadCompat]
          rw [show (if otherEnd G v v1 = w then cw else if otherEnd G v v1 = v then cv else cT (otherEnd G v v1)) =
            cT uv from hT_cX uv huev_in]
          exact fun h => hv1_in h.symm
        · rw [hv0_eq, htvw0, otherEnd_of_tLen_zero G htvw0]
          simp only [cX, hne.symm, ↓reduceIte, threadCompat]; exact hadj.symm
      · rw [hT_cX u huT]
        rcases compB_dart_tLen hM hr211 hy2r hy2r_t huT huy with ht1 | ⟨hur, hyr⟩
        · simp only [ht1, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with hw_e | hv_e | hT_e
          · simp only [cX, hw_e, ↓reduceIte]
            have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r huT)))
              huy ht1 hw_e hw.2.2.1 hw1 hwt1
            have hu_eq : u = otherEnd G w w1 := congrArg Prod.fst ho
            have hin_T : otherEnd G w w1 ∈ T := hu_eq ▸ huT
            rw [hu_eq]; exact hw1_in hin_T
          · simp only [cX, hv_e, hne.symm, ↓reduceIte]
            have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r huT)))
              huy ht1 hv_e hv.1.2.2.1 hv1 hvt1
            have hu_eq : u = uv := congrArg Prod.fst ho
            rw [hu_eq]; exact hv1_in
          · rw [hT_cX _ hT_e]; exact hT_int u huT y huy ht1 hT_e
        · subst u; subst y
          simp only [hy2r_t, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with hw_e | hv_e | hT_e
          · simp only [cX, hw_e, ↓reduceIte]; exact hr2_w hw_e
          · simp only [cX, hv_e, hne.symm, ↓reduceIte]; exact hr2_v hv_e
          · exact absurd hT_e hy2r_notT
    · intro u hu y huy hout
      rw [← extF_eq hM hX f hu huy hout]
      simp only [X, Finset.mem_insert] at hu
      rcases hu with hu | hu | huT
      · subst u
        simp only [cX, ↓reduceIte]
        rcases hw_all y huy with hy | hy | hy <;> subst y
        · simp only [hwt2, threadCompat]; exact hw2_ext hout
        · simp only [hwt1, threadCompat]
          exact hw1_ext (fun hT => hout (by simp [X, hT]))
        · exfalso; apply hout; rw [hw0_eq, otherEnd_of_tLen_zero G htwv0]; simp [X]
      · subst u
        simp only [cX, hne.symm, ↓reduceIte]
        rcases hv_all y huy with hy | hy | hy <;> subst y
        · simp only [hvt2, threadCompat]; exact hv2_ext hout
        · exfalso; apply hout; simp [X, T, huev_in]
        · exfalso; apply hout; rw [hv0_eq, otherEnd_of_tLen_zero G htvw0]; simp [X]
      · rw [hT_cX u huT]
        rcases compB_dart_tLen hM hr211 hy2r hy2r_t huT huy with ht1 | ⟨hur, hyr⟩
        · simp only [ht1, threadCompat]
          have houtT : otherEnd G u y ∉ T := fun h => hout (by simp [X, h])
          refine hT_ext u huT y huy ht1 houtT ?_ ?_
          · intro heq; apply hout
            have h1 : u = uv := congrArg Prod.fst heq; have h2 : y = yv := congrArg Prod.snd heq
            subst u; subst y; rw [hyev_end]; simp [X]
          · intro _ heq; apply hout
            have h1 : u = otherEnd G w w1 := congrArg Prod.fst heq
            have h2 : y = otherPrev G w w1 := congrArg Prod.snd heq
            subst u; subst y
            have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw1
            rw [show otherEnd G (otherEnd G w w1) (otherPrev G w w1) = w from congrArg Prod.fst ho]
            simp [X]
        · subst u; subst y
          simp only [hy2r_t, threadCompat]; exact hr2_ext hout
  -- Split: does w's 1-thread w1 leave T or enter T?
  by_cases hw1T : otherEnd G w w1 ∈ T
  · -- Case H4b: w1 enters T! Apply activeTree_two_exits to T at (uw, yw) and (uv, yv)!
    let uw := otherEnd G w w1
    let yw := otherPrev G w w1
    have hyw_adj : G.Adj uw yw := otherDart_adj G hw1
    have hyw_t1 : tLen G uw yw = 1 := by
      rw [tLen_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw1, hwt1]
    have hyw_end : otherEnd G uw yw = w :=
      congrArg Prod.fst (otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw1)
    have hne_wv_dart : (uw, yw) ≠ (uv, yv) := fun heq => by
      have h1 : uw = uv := congrArg Prod.fst heq; have h2 : yw = yv := congrArg Prod.snd heq
      exact hne (hyw_end.symm.trans ((by rw [h1, h2] : otherEnd G uw yw = otherEnd G uv yv).trans hyev_end))
    rcases activeTree_two_exits hM hr211 uw yw uv yv hw1T hyw_adj hyw_t1 (hyw_end.symm ▸ hw_notT)
        huev_in hyev_adj hyev_t1 (hyev_end.symm ▸ hv_notT) hne_wv_dart ef with
      ⟨Mw, Mv, hMw, hMv, hText⟩ | ⟨x_r, M0, Mw, Mv, hM0, hMw, hMv, hText⟩
    · -- Split at r!
      by_cases hrw : otherEnd G r y2r = w
      · obtain ⟨cr, cw, hcwM, hcw_ne, cv, hcvM, hcv_ne, hadj⟩ :=
          strongPath_two_exits_self_fw hMw hMv (ef v v2)
        obtain ⟨cT, hcr, hcuw, hcuv, hTint, hText'⟩ := hText cr cw cv hcwM hcvM
        refine hglue cw cv cT hadj
          (fun hout => absurd (by
            have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hr211.1; omega) hy2r hy2r_t hrw hw.2.1 hw2 hwt2
            rw [hsym.2]; simp [X, hrT]) hout)
          (fun _ => hcr ▸ hcw_ne) (fun _ => hcv_ne)
          (fun hvr => absurd (by
            have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hv.1.1; omega) hv2 hvt2 hvr hr211.2.1 hy2r hy2r_t
            exact hsym.2.symm.trans hrw) hne.symm)
          (fun hout => absurd (by rw [hrw]; simp [X]) hout)
          (fun _ => hcr ▸ hcw_ne.symm) (fun h => absurd (hrw.symm.trans h) hne)
          (fun h => absurd hw1T h) (fun _ => hcuw) hcuv hTint
          (fun u hu y huy ht1 hout hnev hnew => hText' u hu y huy ht1 hout (hnew hw1T) hnev)
      · by_cases hrv : otherEnd G r y2r = v
        · -- r -(2)- v: use strongPath_two_exits_self_zv with c = ef w w2 + 1!
          obtain ⟨cr, cw, hcw_in, cv, hcvM, hcv_ne, hadj⟩ :=
            strongPath_two_exits_self_zv hMw hMv (ef w w2 + 1)
          obtain ⟨hcwM, hcwNA⟩ := Finset.mem_inter.mp hcw_in
          have hcw_ne : cw ≠ ef w w2 := fun h => by
            rw [h, mem_nonAdjSet] at hcwNA
            exact hcwNA ((by decide : ∀ a : Fin 5, (cycleGraph 5).Adj (a + 1) a) (ef w w2))
          obtain ⟨cT, hcr, hcuw, hcuv, hTint, hText'⟩ := hText cr cw cv hcwM hcvM
          refine hglue cw cv cT hadj (fun _ => hcw_ne)
            (fun hwr => absurd (by
              have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2 hwt2 hwr hr211.2.1 hy2r hy2r_t
              exact hsym.2.symm.trans hrv) hne)
            (fun hout => absurd (by
              have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hr211.1; omega) hy2r hy2r_t hrv hv.1.2.1 hv2 hvt2
              rw [hsym.2]; simp [X, hrT]) hout)
            (fun _ => hcr ▸ hcv_ne)
            (fun hout => absurd (by rw [hrv]; simp [X]) hout)
            (fun h => absurd (hrv.symm.trans h) hne.symm) (fun _ => hcr ▸ hcv_ne.symm)
            (fun h => absurd hw1T h) (fun _ => hcuw) hcuv hTint
            (fun u hu y huy ht1 hout hnev hnew => hText' u hu y huy ht1 hout (hnew hw1T) hnev)
        · -- r's 2-thread leaves X!
          have hr_out : otherEnd G r y2r ∉ X := by
            simp only [X, Finset.mem_insert, not_or]; exact ⟨hrw, hrv, hy2r_notT⟩
          have hA4 : 3 ≤ (Finset.univ.erase (ef r y2r)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨cr, hcrE, cw, hcwM, hcw_ne, cv, hcvM, hcv_ne, hadj⟩ :=
            strongPath_two_exits_erase_triple hMw hMv (ef w w2) (ef v v2) hA4
          obtain ⟨hcr_ne, _⟩ := Finset.mem_erase.mp hcrE
          obtain ⟨cT, hcr, hcuw, hcuv, hTint, hText'⟩ := hText cr cw cv hcwM hcvM
          refine hglue cw cv cT hadj (fun _ => hcw_ne)
            (fun hwr => absurd (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2 hwt2 hwr hr211.2.1 hy2r hy2r_t).2 hrw)
            (fun _ => hcv_ne)
            (fun hvr => absurd (otherEnd_t2_symm_of_cnt1 hM (by have := hv.1.1; omega) hv2 hvt2 hvr hr211.2.1 hy2r hy2r_t).2 hrv)
            (fun _ => hcr ▸ hcr_ne) (fun h => absurd h hrw) (fun h => absurd h hrv)
            (fun h => absurd hw1T h) (fun _ => hcuw) hcuv hTint
            (fun u hu y huy ht1 hout hnev hnew => hText' u hu y huy ht1 hout (hnew hw1T) hnev)
    · -- Split below r! Pick cr ∈ (nonAdjSet x_r).erase (ef r y2r) -> |M0 cr| ≥ 3 -> strongPath_two_exits_erase_triple!
      have hLr_ne : ((nonAdjSet x_r).erase (ef r y2r)).Nonempty := by
        rw [← Finset.card_pos]
        have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) (ef r y2r); omega
      obtain ⟨cr, hcrE⟩ := hLr_ne
      obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
      let fw_forb := if otherEnd G r y2r = w then cr else ef w w2
      let fv_forb := if otherEnd G r y2r = v then cr else ef v v2
      obtain ⟨x, hxM0, cw, hcwM, hcw_ne, cv, hcvM, hcv_ne, hadj⟩ :=
        strongPath_two_exits_erase_triple hMw hMv fw_forb fv_forb (strongPath_card_ge_three hM0 cr)
      obtain ⟨cT, hcr, hcuw, hcuv, hTint, hText'⟩ := hText cr hcr_na x hxM0 cw hcwM cv hcvM
      refine hglue cw cv cT hadj ?_ ?_ ?_ ?_ (fun _ => hcr ▸ hcr_ne) ?_ ?_
        (fun h => absurd hw1T h) (fun _ => hcuw) hcuv hTint
        (fun u hu y huy ht1 hout hnev hnew => hText' u hu y huy ht1 hout (hnew hw1T) hnev)
      · intro hout
        have hrw : otherEnd G r y2r ≠ w := fun h => hout (by
          have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hr211.1; omega) hy2r hy2r_t h hw.2.1 hw2 hwt2
          rw [hsym.2]; simp [X, hrT])
        simpa [fw_forb, hrw] using hcw_ne
      · intro hwr
        have hrw := (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2 hwt2 hwr hr211.2.1 hy2r hy2r_t).2
        rw [hcr]; simpa [fw_forb, hrw] using hcw_ne
      · intro hout
        have hrv : otherEnd G r y2r ≠ v := fun h => hout (by
          have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hr211.1; omega) hy2r hy2r_t h hv.1.2.1 hv2 hvt2
          rw [hsym.2]; simp [X, hrT])
        simpa [fv_forb, hrv] using hcv_ne
      · intro hvr
        have hrv := (otherEnd_t2_symm_of_cnt1 hM (by have := hv.1.1; omega) hv2 hvt2 hvr hr211.2.1 hy2r hy2r_t).2
        rw [hcr]; simpa [fv_forb, hrv] using hcv_ne
      · intro hrw; rw [hcr]; exact (by simpa [fw_forb, hrw] using hcw_ne : cw ≠ cr).symm
      · intro hrv; rw [hcr]; exact (by simpa [fv_forb, hrv] using hcv_ne : cv ≠ cr).symm
  · -- Case H4a: w1 leaves T! Apply activeTree_one_exit to T at (uv, yv)!
    obtain ⟨x_r, M, hMsp, hText⟩ :=
      activeTree_one_exit hM hr211 uv yv huev_in hyev_adj hyev_t1 (hyev_end.symm ▸ hv_notT) ef
    by_cases hrw : otherEnd G r y2r = w
    · -- r -(2)- w! Pick cw ∈ nonAdjSet (ef w w1) \ adjSet (ef v v2) (3 > 2)!
      have hrem : 1 ≤ (nonAdjSet (ef w w1) \ adjSet (ef v v2)).card := by
        have h1 := Finset.card_sdiff_add_card_inter (nonAdjSet (ef w w1)) (adjSet (ef v v2))
        have h2 : (nonAdjSet (ef w w1) ∩ adjSet (ef v v2)).card ≤ 2 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [card_adjSet])
        have h3 := card_nonAdjSet (ef w w1); omega
      obtain ⟨cw, hcw⟩ := Finset.card_pos.mp hrem
      obtain ⟨hcw_na, hcw_notadj⟩ := Finset.mem_sdiff.mp hcw
      have hLr : 2 ≤ ((nonAdjSet x_r).erase cw).card := by
        have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) cw; omega
      have hM4 := strongPath_union_ge_four hMsp hLr
      obtain ⟨cv, hcv_adj, hcvU⟩ := fin5_inter_nonempty
        (by rw [card_adjSet]; omega : 6 ≤ (adjSet cw).card + (((nonAdjSet x_r).erase cw).biUnion M).card)
      obtain ⟨cr, hcrE, hcvM⟩ := Finset.mem_biUnion.mp hcvU
      obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
      have hadj : (cycleGraph 5).Adj cw cv := mem_adjSet.mp hcv_adj
      have hcv_ne : cv ≠ ef v v2 := fun h => hcw_notadj (mem_adjSet.mpr (h ▸ hadj.symm))
      obtain ⟨cT, hcr, hcuv, hTint, hText'⟩ := hText cr hcr_na cv hcvM
      refine hglue cw cv cT hadj
        (fun hout => absurd (by
          have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hr211.1; omega) hy2r hy2r_t hrw hw.2.1 hw2 hwt2
          rw [hsym.2]; simp [X, hrT]) hout)
        (fun _ => hcr ▸ hcr_ne.symm) (fun _ => hcv_ne)
        (fun hvr => absurd ((otherEnd_t2_symm_of_cnt1 hM (by have := hv.1.1; omega) hv2 hvt2 hvr hr211.2.1 hy2r hy2r_t).2.symm.trans hrw) hne.symm)
        (fun hout => absurd (by rw [hrw]; simp [X]) hout)
        (fun _ => hcr ▸ hcr_ne) (fun h => absurd (hrw.symm.trans h) hne)
        (fun _ h => (mem_nonAdjSet.mp hcw_na) h.symm) (fun h => absurd h hw1T) hcuv hTint
        (fun u hu y huy ht1 hout hnev _ => hText' u hu y huy ht1 hout hnev)
    · let Lw := (nonAdjSet (ef w w1)).erase (ef w w2)
      have hLw : 2 ≤ Lw.card := by
        dsimp only [Lw]; have h1 := card_nonAdjSet (ef w w1)
        have h2 := card_erase_ge (A := nonAdjSet (ef w w1)) (ef w w2); omega
      have hLw_img := card_adj_image_ge_three hLw
      by_cases hrv : otherEnd G r y2r = v
      · -- r -(2)- v! Use strongPath_self_avoid_ge_four!
        have hSv4 := strongPath_self_avoid_ge_four hMsp (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x_r).card)
        obtain ⟨cw, hcw, cv, hcvS, hadj⟩ := exists_adj_between (by omega :
          6 ≤ (adjImage Lw).card + (Finset.univ.filter (fun cv : Fin 5 => ∃ cr ∈ nonAdjSet x_r, cr ≠ cv ∧ cv ∈ M cr)).card)
        obtain ⟨_, cr, hcr_na, hcr_ne, hcvM⟩ := Finset.mem_filter.mp hcvS
        obtain ⟨hcw_ne2, hcw_na1⟩ := Finset.mem_erase.mp hcw
        obtain ⟨cT, hcr, hcuv, hTint, hText'⟩ := hText cr hcr_na cv hcvM
        refine hglue cw cv cT hadj (fun _ => hcw_ne2)
          (fun hwr => absurd (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2 hwt2 hwr hr211.2.1 hy2r hy2r_t).2 hrw)
          (fun hout => absurd (by
            have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hr211.1; omega) hy2r hy2r_t hrv hv.1.2.1 hv2 hvt2
            rw [hsym.2]; simp [X, hrT]) hout)
          (fun _ => hcr ▸ hcr_ne.symm)
          (fun hout => absurd (by rw [hrv]; simp [X]) hout)
          (fun h => absurd h hrw) (fun _ => hcr ▸ hcr_ne)
          (fun _ h => (mem_nonAdjSet.mp hcw_na1) h.symm) (fun h => absurd h hw1T) hcuv hTint
          (fun u hu y huy ht1 hout hnev _ => hText' u hu y huy ht1 hout hnev)
      · -- r's 2-thread leaves X!
        have hLr : 2 ≤ ((nonAdjSet x_r).erase (ef r y2r)).card := by
          have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) (ef r y2r); omega
        have hM4 := strongPath_union_ge_four hMsp hLr
        let Sv := (((nonAdjSet x_r).erase (ef r y2r)).biUnion M).erase (ef v v2)
        have hSv3 : 3 ≤ Sv.card := by
          dsimp only [Sv]; have := card_erase_ge (A := ((nonAdjSet x_r).erase (ef r y2r)).biUnion M) (ef v v2); omega
        obtain ⟨cw, hcw, cv, hcvS, hadj⟩ := exists_adj_between (by omega : 6 ≤ (adjImage Lw).card + Sv.card)
        obtain ⟨hcv_ne2, hcvU⟩ := Finset.mem_erase.mp hcvS
        obtain ⟨cr, hcrE, hcvM⟩ := Finset.mem_biUnion.mp hcvU
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        obtain ⟨hcw_ne2, hcw_na1⟩ := Finset.mem_erase.mp hcw
        obtain ⟨cT, hcr, hcuv, hTint, hText'⟩ := hText cr hcr_na cv hcvM
        refine hglue cw cv cT hadj (fun _ => hcw_ne2)
          (fun hwr => absurd (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2 hwt2 hwr hr211.2.1 hy2r hy2r_t).2 hrw)
          (fun _ => hcv_ne2)
          (fun hvr => absurd (otherEnd_t2_symm_of_cnt1 hM (by have := hv.1.1; omega) hv2 hvt2 hvr hr211.2.1 hy2r hy2r_t).2 hrv)
          (fun _ => hcr ▸ hcr_ne) (fun h => absurd h hrw) (fun h => absurd h hrv)
          (fun _ h => (mem_nonAdjSet.mp hcw_na1) h.symm) (fun h => absurd h hw1T) hcuv hTint
          (fun u hu y huy ht1 hout hnev _ => hText' u hu y huy ht1 hout hnev)

/-- **Hub Reduction H6:** No `(1, 0, 0)`-vertex with a heavy `1`-thread is adjacent (`tLen = 0`)
to two distinct `(2, 2, 0)`-vertices. -/
theorem no_H6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v₁ v₂ : V}
    (hw : is100 G w) (hheavy : ∃ y, isHeavyDart G hM w y)
    (hv₁ : is220 G v₁) (hv₂ : is220 G v₂) (hne12 : v₁ ≠ v₂)
    (hw1 : G.Adj w v₁) (hw2 : G.Adj w v₂) : False := by
  have hnew1 : w ≠ v₁ := G.ne_of_adj hw1
  have hnew2 : w ≠ v₂ := G.ne_of_adj hw2
  obtain ⟨w1, w0a, w0b, hw1d, hw0a, hw0b, hwt1, hwt0a, hwt0b, hne0ab, _, _, hw_all⟩ := extract_100 hM hw
  obtain ⟨v1a, v1b, v10, hv1a, hv1b, hv10, hv1at, hv1bt, hv10t, _, _, _, hv1_all⟩ := extract_220 hM hv₁
  obtain ⟨v2a, v2b, v20, hv2a, hv2b, hv20, hv2at, hv2bt, hv20t, _, _, _, hv2_all⟩ := extract_220 hM hv₂
  have htw1_0 : tLen G w v₁ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw1).mpr (by have := hv₁.1; omega)
  have htw2_0 : tLen G w v₂ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw2).mpr (by have := hv₂.1; omega)
  have ht1w_0 : tLen G v₁ w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv₁.1; omega) hw1.symm).mpr (by have := hw.1; omega)
  have ht2w_0 : tLen G v₂ w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv₂.1; omega) hw2.symm).mpr (by have := hw.1; omega)
  have hw_all' : ∀ y, G.Adj w y → y = w1 ∨ y = v₁ ∨ y = v₂ := fun y hy => by
    have hv1_in : v₁ = w0a ∨ v₁ = w0b := by
      rcases hw_all v₁ hw1 with h | h | h; rw [h, hwt1] at htw1_0; omega; exact Or.inl h; exact Or.inr h
    have hv2_in : v₂ = w0a ∨ v₂ = w0b := by
      rcases hw_all v₂ hw2 with h | h | h; rw [h, hwt1] at htw2_0; omega; exact Or.inl h; exact Or.inr h
    rcases hw_all y hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hv1_in with h | h <;> rcases hv2_in with h' | h'
      · exact absurd (h.trans h'.symm) hne12
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h'.symm)
      · exact absurd (h.trans h'.symm) hne12
    · rcases hv1_in with h | h <;> rcases hv2_in with h' | h'
      · exact absurd (h.trans h'.symm) hne12
      · exact Or.inr (Or.inr h'.symm)
      · exact Or.inr (Or.inl h.symm)
      · exact absurd (h.trans h'.symm) hne12
  have hv10_eq : v10 = w := by
    rcases hv1_all w hw1.symm with h | h | h
    · rw [h, hv1at] at ht1w_0; omega
    · rw [h, hv1bt] at ht1w_0; omega
    · exact h.symm
  have hv20_eq : v20 = w := by
    rcases hv2_all w hw2.symm with h | h | h
    · rw [h, hv2at] at ht2w_0; omega
    · rw [h, hv2bt] at ht2w_0; omega
    · exact h.symm
  have hw_notVB : w ∉ VB G := not_mem_VB_of_tLen_zero hM hw1 htw1_0
  have hv1_notVB : v₁ ∉ VB G := not_mem_VB_of_tLen_zero hM hw1.symm ht1w_0
  have hv2_notVB : v₂ ∉ VB G := not_mem_VB_of_tLen_zero hM hw2.symm ht2w_0
  have hw1_heavy : isHeavyDart G hM w w1 := by
    obtain ⟨yh, hyh⟩ := hheavy
    rcases hw_all' yh hyh.1 with rfl | rfl | rfl
    · exact hyh
    · have := hyh.2.1; omega
    · have := hyh.2.1; omega
  obtain ⟨r, hr211, huw_in, hyw_adj, hyw_t1, hyw_end, hw_notT⟩ :=
    heavyDart_exit hM (by have := hw.1; omega) hw_notVB hw1_heavy
  let T := compB G hM r
  let uw := otherEnd G w w1
  let yw := otherPrev G w w1
  have hv1_notT : v₁ ∉ T := fun h => hv1_notVB (compB_subset_VB G hM r h)
  have hv2_notT : v₂ ∉ T := fun h => hv2_notVB (compB_subset_VB G hM r h)
  obtain ⟨_, _, y2r, _, _, hy2r, _, _, hy2r_t, _, _, _, _⟩ := extract_211_darts hM hr211
  have hrT : r ∈ T := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr211))
  have hy2r_notT : otherEnd G r y2r ∉ T := otherEnd_t2_not_mem_compB hM hr211 hy2r hy2r_t
  let X : Finset V := insert w (insert v₁ (insert v₂ T))
  have hX : X ⊆ V3 G := by
    intro x hx; simp only [X, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hxT
    · exact (mem_V3 G).mpr (by have := hw.1; omega)
    · exact (mem_V3 G).mpr (by have := hv₁.1; omega)
    · exact (mem_V3 G).mpr (by have := hv₂.1; omega)
    · exact VB_subset_V3 G (compB_subset_VB G hM r hxT)
  obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨w, by simp [X]⟩
  let ef := extF hM hX f
  obtain ⟨x_r, M, hMsp, hText⟩ :=
    activeTree_one_exit hM hr211 uw yw huw_in hyw_adj hyw_t1 (hyw_end.symm ▸ hw_notT) ef
  -- Glue helper for H6!
  have hglue : ∀ (cr cw cv1 cv2 : Fin 5),
      cr ∈ nonAdjSet x_r → cw ∈ M cr →
      (cycleGraph 5).Adj cw cv1 → (cycleGraph 5).Adj cw cv2 →
      (otherEnd G r y2r ∉ X → cr ≠ ef r y2r) →
      (otherEnd G r y2r = v₁ → cr ≠ cv1) →
      (otherEnd G r y2r = v₂ → cr ≠ cv2) →
      (otherEnd G v₁ v1a ∉ X → cv1 ≠ ef v₁ v1a) →
      (otherEnd G v₁ v1b ∉ X → cv1 ≠ ef v₁ v1b) →
      (otherEnd G v₂ v2a ∉ X → cv2 ≠ ef v₂ v2a) →
      (otherEnd G v₂ v2b ∉ X → cv2 ≠ ef v₂ v2b) →
      ((otherEnd G v₁ v1a = v₂ ∨ otherEnd G v₁ v1b = v₂) → cv1 ≠ cv2) →
      False := by
    intro cr cw cv1 cv2 hcr_na hcwM hadj1 hadj2 hr_ext hr_v1 hr_v2
      h1a_ext h1b_ext h2a_ext h2b_ext h12_2t
    obtain ⟨cT, hcr, hcuw, hTint, hText'⟩ := hText cr hcr_na cw hcwM
    let cX : V → Fin 5 := fun x => if x = w then cw else if x = v₁ then cv1 else if x = v₂ then cv2 else cT x
    have hT_cX : ∀ u ∈ T, cX u = cT u := fun u hu => by
      have huw : u ≠ w := fun h => hw_notT (h ▸ hu)
      have hu1 : u ≠ v₁ := fun h => hv1_notT (h ▸ hu)
      have hu2 : u ≠ v₂ := fun h => hv2_notT (h ▸ hu)
      simp only [cX, huw, hu1, hu2, ↓reduceIte]
    have h2_inT_eq_r : ∀ (a y : V), 3 ≤ G.degree a → G.Adj a y → tLen G a y = 2 →
        otherEnd G a y ∈ T → otherEnd G a y = r := fun a y ha3 hay ht2 hin => by
      by_contra hner
      have h111 := activeB_erase_root_111 hM hr211 (Finset.mem_erase.mpr ⟨hner, hin⟩)
      have hpr_adj : G.Adj (otherEnd G a y) (otherPrev G a y) := otherDart_adj G hay
      have hpr_t2 : tLen G (otherEnd G a y) (otherPrev G a y) = 2 := by
        rw [tLen_otherDart G hM.minDeg_ge_two ha3 hay, ht2]
      have := tLen_eq_one_of_is111 hM h111 hpr_adj; omega
    have hne_w_v1 : cw ≠ cv1 := (cycleGraph 5).ne_of_adj hadj1
    have hne_w_v2 : cw ≠ cv2 := (cycleGraph 5).ne_of_adj hadj2
    have h12_symm : (otherEnd G v₂ v2a = v₁ ∨ otherEnd G v₂ v2b = v₁) →
        (otherEnd G v₁ v1a = v₂ ∨ otherEnd G v₁ v1b = v₂) := by
      rintro (h | h)
      · have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv₂.1; omega) hv2a
        have hpa : G.Adj v₁ (otherPrev G v₂ v2a) := h ▸ otherDart_adj G hv2a
        have hpt : tLen G v₁ (otherPrev G v₂ v2a) = 2 := by
          rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hv₂.1; omega) hv2a, hv2at]
        rcases hv1_all _ hpa with hp | hp | hp
        · left; rw [← hp, ← h]; exact congrArg Prod.fst ho
        · right; rw [← hp, ← h]; exact congrArg Prod.fst ho
        · rw [hp, hv10t] at hpt; omega
      · have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv₂.1; omega) hv2b
        have hpa : G.Adj v₁ (otherPrev G v₂ v2b) := h ▸ otherDart_adj G hv2b
        have hpt : tLen G v₁ (otherPrev G v₂ v2b) = 2 := by
          rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hv₂.1; omega) hv2b, hv2bt]
        rcases hv1_all _ hpa with hp | hp | hp
        · left; rw [← hp, ← h]; exact congrArg Prod.fst ho
        · right; rw [← hp, ← h]; exact congrArg Prod.fst ho
        · rw [hp, hv10t] at hpt; omega
    refine hM.no_extend_on_X hX f cX ?_ ?_
    · intro u hu y huy hend
      simp only [X, Finset.mem_insert] at hu
      rcases hu with hu | hu | hu | huT
      · subst u
        rcases hw_all' y huy with hy | hy | hy <;> subst y
        · simp only [cX, ↓reduceIte, hwt1, threadCompat]
          rw [show (if otherEnd G w w1 = w then cw else if otherEnd G w w1 = v₁ then cv1 else if otherEnd G w w1 = v₂ then cv2 else cT (otherEnd G w w1)) =
            cT uw from hT_cX uw huw_in]
          exact fun h => hcuw h.symm
        · rw [htw1_0, otherEnd_of_tLen_zero G htw1_0]
          simp only [cX, ↓reduceIte, hnew1.symm, threadCompat]; exact hadj1
        · rw [htw2_0, otherEnd_of_tLen_zero G htw2_0]
          simp only [cX, ↓reduceIte, hnew2.symm, hne12.symm, threadCompat]; exact hadj2
      · subst u
        rcases hv1_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, hnew1.symm, ↓reduceIte, hv1at, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | h | hT
          · simp only [h, ↓reduceIte]; exact hne_w_v1.symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact h12_2t (Or.inl h)
          · have her := h2_inT_eq_r v₁ v1a (by have := hv₁.1; omega) huy hv1at hT
            rw [her, show (if r = w then cw else if r = v₁ then cv1 else if r = v₂ then cv2 else cT r) = cT r from hT_cX r hrT, hcr]
            exact (hr_v1 (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1; omega) huy hv1at her hr211.2.1 hy2r hy2r_t).2).symm
        · simp only [cX, hnew1.symm, ↓reduceIte, hv1bt, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | h | hT
          · simp only [h, ↓reduceIte]; exact hne_w_v1.symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact h12_2t (Or.inr h)
          · have her := h2_inT_eq_r v₁ v1b (by have := hv₁.1; omega) huy hv1bt hT
            rw [her, show (if r = w then cw else if r = v₁ then cv1 else if r = v₂ then cv2 else cT r) = cT r from hT_cX r hrT, hcr]
            exact (hr_v1 (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1; omega) huy hv1bt her hr211.2.1 hy2r hy2r_t).2).symm
        · rw [hv10_eq, ht1w_0, otherEnd_of_tLen_zero G ht1w_0]
          simp only [cX, hnew1.symm, ↓reduceIte, threadCompat]; exact hadj1.symm
      · subst u
        rcases hv2_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2at, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | h | hT
          · simp only [h, ↓reduceIte]; exact hne_w_v2.symm
          · simp only [h, hnew1.symm, ↓reduceIte]; exact (h12_2t (h12_symm (Or.inl h))).symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · have her := h2_inT_eq_r v₂ v2a (by have := hv₂.1; omega) huy hv2at hT
            rw [her, show (if r = w then cw else if r = v₁ then cv1 else if r = v₂ then cv2 else cT r) = cT r from hT_cX r hrT, hcr]
            exact (hr_v2 (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1; omega) huy hv2at her hr211.2.1 hy2r hy2r_t).2).symm
        · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2bt, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | h | hT
          · simp only [h, ↓reduceIte]; exact hne_w_v2.symm
          · simp only [h, hnew1.symm, ↓reduceIte]; exact (h12_2t (h12_symm (Or.inr h))).symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · have her := h2_inT_eq_r v₂ v2b (by have := hv₂.1; omega) huy hv2bt hT
            rw [her, show (if r = w then cw else if r = v₁ then cv1 else if r = v₂ then cv2 else cT r) = cT r from hT_cX r hrT, hcr]
            exact (hr_v2 (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1; omega) huy hv2bt her hr211.2.1 hy2r hy2r_t).2).symm
        · rw [hv20_eq, ht2w_0, otherEnd_of_tLen_zero G ht2w_0]
          simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, threadCompat]; exact hadj2.symm
      · rw [hT_cX u huT]
        rcases compB_dart_tLen hM hr211 hy2r hy2r_t huT huy with ht1 | ⟨hur, hyr⟩
        · simp only [ht1, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with hw_e | hv1_e | hv2_e | hT_e
          · simp only [cX, hw_e, ↓reduceIte]
            have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r huT)))
              huy ht1 hw_e hw.2.1 hw1d hwt1
            rw [show u = uw from congrArg Prod.fst ho]; exact hcuw
          · exact absurd hv1_e (otherEnd_t1_ne_of_cnt0 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r huT))) huy ht1 (cnt1_eq_zero_of_is220 hM hv₁))
          · exact absurd hv2_e (otherEnd_t1_ne_of_cnt0 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r huT))) huy ht1 (cnt1_eq_zero_of_is220 hM hv₂))
          · rw [hT_cX _ hT_e]; exact hTint u huT y huy ht1 hT_e
        · subst u; subst y
          simp only [hy2r_t, threadCompat, hcr]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with hw_e | hv1_e | hv2_e | hT_e
          · exact absurd hw_e (otherEnd_t2_ne_of_cnt0 hM (by have := hr211.1; omega) hy2r hy2r_t (cnt2_eq_zero_of_is100 hM hw))
          · simp only [cX, hv1_e, hnew1.symm, ↓reduceIte]; exact hr_v1 hv1_e
          · simp only [cX, hv2_e, hnew2.symm, hne12.symm, ↓reduceIte]; exact hr_v2 hv2_e
          · exact absurd hT_e hy2r_notT
    · intro u hu y huy hout
      rw [← extF_eq hM hX f hu huy hout]
      simp only [X, Finset.mem_insert] at hu
      rcases hu with hu | hu | hu | huT
      · subst u
        rcases hw_all' y huy with hy | hy | hy <;> subst y
        · exfalso; apply hout; simp [X, T, huw_in]
        · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw1_0]; simp [X]
        · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw2_0]; simp [X]
      · subst u
        simp only [cX, hnew1.symm, ↓reduceIte]
        rcases hv1_all y huy with hy | hy | hy <;> subst y
        · simp only [hv1at, threadCompat]; exact h1a_ext hout
        · simp only [hv1bt, threadCompat]; exact h1b_ext hout
        · exfalso; apply hout; rw [hv10_eq, otherEnd_of_tLen_zero G ht1w_0]; simp [X]
      · subst u
        simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte]
        rcases hv2_all y huy with hy | hy | hy <;> subst y
        · simp only [hv2at, threadCompat]; exact h2a_ext hout
        · simp only [hv2bt, threadCompat]; exact h2b_ext hout
        · exfalso; apply hout; rw [hv20_eq, otherEnd_of_tLen_zero G ht2w_0]; simp [X]
      · rw [hT_cX u huT]
        rcases compB_dart_tLen hM hr211 hy2r hy2r_t huT huy with ht1 | ⟨hur, hyr⟩
        · simp only [ht1, threadCompat]
          have houtT : otherEnd G u y ∉ T := fun h => hout (by simp [X, h])
          refine hText' u huT y huy ht1 houtT fun heq => hout ?_
          have h1 : u = uw := congrArg Prod.fst heq; have h2 : y = yw := congrArg Prod.snd heq
          subst u; subst y; rw [hyw_end]; simp [X]
        · subst u; subst y
          simp only [hy2r_t, threadCompat, hcr]; exact hr_ext hout
  -- Build external-colour-avoiding lists Av1, Av2 (each size ≥ 3, or ≥ 4 when 1 dart is internal)!
  let Av1 := (Finset.univ.filter (fun c : Fin 5 =>
    (otherEnd G v₁ v1a ∉ X → c ≠ ef v₁ v1a) ∧ (otherEnd G v₁ v1b ∉ X → c ≠ ef v₁ v1b)))
  let Av2 := (Finset.univ.filter (fun c : Fin 5 =>
    (otherEnd G v₂ v2a ∉ X → c ≠ ef v₂ v2a) ∧ (otherEnd G v₂ v2b ∉ X → c ≠ ef v₂ v2b)))
  have hAv1_3 : 3 ≤ Av1.card := by
    have hsub : ((Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a)).erase (ef v₁ v1b) ⊆ Av1 := by
      intro c hc; obtain ⟨hb, ha⟩ := Finset.mem_erase.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp ha).1, fun _ => hb⟩
    have h1 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    have h2 := card_erase_ge (A := Finset.univ) (ef v₁ v1a)
    have h3 := card_erase_ge (A := (Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a)) (ef v₁ v1b)
    have h4 := Finset.card_le_card hsub; omega
  have hAv2_3 : 3 ≤ Av2.card := by
    have hsub : ((Finset.univ : Finset (Fin 5)).erase (ef v₂ v2a)).erase (ef v₂ v2b) ⊆ Av2 := by
      intro c hc; obtain ⟨hb, ha⟩ := Finset.mem_erase.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp ha).1, fun _ => hb⟩
    have h1 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    have h2 := card_erase_ge (A := Finset.univ) (ef v₂ v2a)
    have h3 := card_erase_ge (A := (Finset.univ : Finset (Fin 5)).erase (ef v₂ v2a)) (ef v₂ v2b)
    have h4 := Finset.card_le_card hsub; omega
  have hAv1_4_of_in : (otherEnd G v₁ v1a ∈ X ∨ otherEnd G v₁ v1b ∈ X) → 4 ≤ Av1.card := by
    rintro (ha | hb)
    · have hsub : (Finset.univ : Finset (Fin 5)).erase (ef v₁ v1b) ⊆ Av1 := fun c hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun h => absurd ha h, fun _ => (Finset.mem_erase.mp hc).1⟩
      have h1 : ((Finset.univ : Finset (Fin 5)).erase (ef v₁ v1b)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hsub; omega
    · have hsub : (Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a) ⊆ Av1 := fun c hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp hc).1, fun h => absurd hb h⟩
      have h1 : ((Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hsub; omega
  have hAv2_4_of_in : (otherEnd G v₂ v2a ∈ X ∨ otherEnd G v₂ v2b ∈ X) → 4 ≤ Av2.card := by
    rintro (ha | hb)
    · have hsub : (Finset.univ : Finset (Fin 5)).erase (ef v₂ v2b) ⊆ Av2 := fun c hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun h => absurd ha h, fun _ => (Finset.mem_erase.mp hc).1⟩
      have h1 : ((Finset.univ : Finset (Fin 5)).erase (ef v₂ v2b)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hsub; omega
    · have hsub : (Finset.univ : Finset (Fin 5)).erase (ef v₂ v2a) ⊆ Av2 := fun c hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp hc).1, fun h => absurd hb h⟩
      have h1 : ((Finset.univ : Finset (Fin 5)).erase (ef v₂ v2a)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hsub; omega
  have h12_v2_in : (otherEnd G v₁ v1a = v₂ ∨ otherEnd G v₁ v1b = v₂) →
      (otherEnd G v₂ v2a ∈ X ∨ otherEnd G v₂ v2b ∈ X) := by
    rintro (h | h)
    · have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv₁.1; omega) hv1a
      have hpa : G.Adj v₂ (otherPrev G v₁ v1a) := h ▸ otherDart_adj G hv1a
      have hpt : tLen G v₂ (otherPrev G v₁ v1a) = 2 := by
        rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hv₁.1; omega) hv1a, hv1at]
      rcases hv2_all _ hpa with hp | hp | hp
      · left; rw [← hp, ← h, show otherEnd G (otherEnd G v₁ v1a) (otherPrev G v₁ v1a) = v₁ from congrArg Prod.fst ho]; simp [X]
      · right; rw [← hp, ← h, show otherEnd G (otherEnd G v₁ v1a) (otherPrev G v₁ v1a) = v₁ from congrArg Prod.fst ho]; simp [X]
      · rw [hp, hv20t] at hpt; omega
    · have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv₁.1; omega) hv1b
      have hpa : G.Adj v₂ (otherPrev G v₁ v1b) := h ▸ otherDart_adj G hv1b
      have hpt : tLen G v₂ (otherPrev G v₁ v1b) = 2 := by
        rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hv₁.1; omega) hv1b, hv1bt]
      rcases hv2_all _ hpa with hp | hp | hp
      · left; rw [← hp, ← h, show otherEnd G (otherEnd G v₁ v1b) (otherPrev G v₁ v1b) = v₁ from congrArg Prod.fst ho]; simp [X]
      · right; rw [← hp, ← h, show otherEnd G (otherEnd G v₁ v1b) (otherPrev G v₁ v1b) = v₁ from congrArg Prod.fst ho]; simp [X]
      · rw [hp, hv20t] at hpt; omega
  -- Helper when r -(2)- v₁ (symmetric to r -(2)- v₂)!
  have hrv_case : ∀ (h_r1 : otherEnd G r y2r = v₁) (h_r2 : otherEnd G r y2r ≠ v₂), False := by
    intro h_r1 h_r2
    -- One of v1a, v1b goes to r ∈ X, so |Av1| ≥ 4!
    have hv1_to_r : otherEnd G v₁ v1a = r ∨ otherEnd G v₁ v1b = r := by
      have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hr211.1; omega) hy2r
      have hpa : G.Adj v₁ (otherPrev G r y2r) := h_r1 ▸ otherDart_adj G hy2r
      have hpt : tLen G v₁ (otherPrev G r y2r) = 2 := by
        rw [← h_r1, tLen_otherDart G hM.minDeg_ge_two (by have := hr211.1; omega) hy2r, hy2r_t]
      rcases hv1_all _ hpa with hp | hp | hp
      · left; rw [← hp, ← h_r1]; exact congrArg Prod.fst ho
      · right; rw [← hp, ← h_r1]; exact congrArg Prod.fst ho
      · rw [hp, hv10t] at hpt; omega
    have hAv1_4 : 4 ≤ Av1.card := hAv1_4_of_in (by rcases hv1_to_r with h | h; exact Or.inl (by rw [h]; simp [X, hrT]); exact Or.inr (by rw [h]; simp [X, hrT]))
    by_cases h12 : otherEnd G v₁ v1a = v₂ ∨ otherEnd G v₁ v1b = v₂
    · -- Both v1a, v1b are internal (one to r, one to v2), so Av1 = univ and |Av2| ≥ 4!
      have hAv1_u : Av1 = Finset.univ := by
        apply Finset.eq_univ_of_forall; intro c
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_, ?_⟩
        · intro hout; rcases hv1_to_r with ha | hb <;> rcases h12 with h2a | h2b
          · exact absurd (by rw [ha]; simp [X, hrT]) hout
          · exact absurd (by rw [ha]; simp [X, hrT]) hout
          · exact absurd (by rw [h2a]; simp [X]) hout
          · exact absurd (hb.symm.trans h2b) (fun h => hv2_notT (h ▸ hrT))
        · intro hout; rcases hv1_to_r with ha | hb <;> rcases h12 with h2a | h2b
          · exact absurd (ha.symm.trans h2a) (fun h => hv2_notT (h ▸ hrT))
          · exact absurd (by rw [h2b]; simp [X]) hout
          · exact absurd (by rw [hb]; simp [X, hrT]) hout
          · exact absurd (by rw [hb]; simp [X, hrT]) hout
      have hAv2_4 : 4 ≤ Av2.card := hAv2_4_of_in (h12_v2_in h12)
      obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four hAv2_4
      -- Pick cv1 = z! Then |M((nonAdjSet x_r).erase z)| ≥ 4 hits adjSet z at cw, and other nb of cw is cv2 ≠ z (in Av2)!
      have hLr : 2 ≤ ((nonAdjSet x_r).erase z).card := by
        have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) z; omega
      have hM4 := strongPath_union_ge_four hMsp hLr
      obtain ⟨cw, hcw_adj, hcwU⟩ := fin5_inter_nonempty
        (by rw [card_adjSet]; omega : 6 ≤ (adjSet z).card + (((nonAdjSet x_r).erase z).biUnion M).card)
      obtain ⟨cr, hcrE, hcwM⟩ := Finset.mem_biUnion.mp hcwU
      obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
      have hcw_z : (cycleGraph 5).Adj cw z := (mem_adjSet.mp hcw_adj).symm
      have hrem : 1 ≤ ((adjSet cw).erase z).card := by
        rw [Finset.card_erase_of_mem (mem_adjSet.mpr hcw_z), card_adjSet]
      obtain ⟨cv2, hcv2E⟩ := Finset.card_pos.mp hrem
      obtain ⟨hcv2_nez, hcv2_adj⟩ := Finset.mem_erase.mp hcv2E
      have hcv1_mem : z ∈ Av1 := hAv1_u.symm ▸ Finset.mem_univ z
      have hcv2_mem : cv2 ∈ Av2 := hz cv2 hcv2_nez
      obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hcv1_mem).2
      obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hcv2_mem).2
      exact hglue cr cw z cv2 hcr_na hcwM hcw_z (mem_adjSet.mp hcv2_adj)
        (fun hout => absurd (by rw [h_r1]; simp [X]) hout) (fun _ => hcr_ne) (fun h => absurd h h_r2)
        h1a h1b h2a h2b (fun _ => hcv2_nez.symm)
    · -- No 2-thread v₁ -- v₂! |Av1| ≥ 4, |adjImage Av2| ≥ 4 -> pick cv1 ∈ Av1 ∩ nonAdjSet z!
      have hImg2 : 4 ≤ (adjImage Av2).card := card_adj_image_ge_four hAv2_3
      obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four hImg2
      obtain ⟨cv1, hcv1, hcv1_na⟩ := fin5_inter_nonempty
        (by rw [card_nonAdjSet]; omega : 6 ≤ Av1.card + (nonAdjSet z).card)
      have hLr : 2 ≤ ((nonAdjSet x_r).erase cv1).card := by
        have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) cv1; omega
      have hM4 := strongPath_union_ge_four hMsp hLr
      obtain ⟨cw, hcw_adj, hcwU⟩ := fin5_inter_nonempty
        (by rw [card_adjSet]; omega : 6 ≤ (adjSet cv1).card + (((nonAdjSet x_r).erase cv1).biUnion M).card)
      obtain ⟨cr, hcrE, hcwM⟩ := Finset.mem_biUnion.mp hcwU
      obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
      have hcw_nez : cw ≠ z := fun h => (mem_nonAdjSet.mp hcv1_na) (h ▸ mem_adjSet.mp hcw_adj).symm
      obtain ⟨cv2, hcv2, hcv2_adj⟩ := mem_adjImage.mp (hz cw hcw_nez)
      obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hcv1).2
      obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hcv2).2
      exact hglue cr cw cv1 cv2 hcr_na hcwM (mem_adjSet.mp hcw_adj).symm hcv2_adj.symm
        (fun hout => absurd (by rw [h_r1]; simp [X]) hout) (fun _ => hcr_ne) (fun h => absurd h h_r2)
        h1a h1b h2a h2b (fun h => absurd h h12)
  by_cases hr1 : otherEnd G r y2r = v₁
  · exact hrv_case hr1 (fun h => hne12 (hr1.symm.trans h))
  · by_cases hr2 : otherEnd G r y2r = v₂
    · -- Symmetric to hr1: swap v₁ and v₂!
      have hv2_to_r : otherEnd G v₂ v2a = r ∨ otherEnd G v₂ v2b = r := by
        have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hr211.1; omega) hy2r
        have hpa : G.Adj v₂ (otherPrev G r y2r) := hr2 ▸ otherDart_adj G hy2r
        have hpt : tLen G v₂ (otherPrev G r y2r) = 2 := by
          rw [← hr2, tLen_otherDart G hM.minDeg_ge_two (by have := hr211.1; omega) hy2r, hy2r_t]
        rcases hv2_all _ hpa with hp | hp | hp
        · left; rw [← hp, ← hr2]; exact congrArg Prod.fst ho
        · right; rw [← hp, ← hr2]; exact congrArg Prod.fst ho
        · rw [hp, hv20t] at hpt; omega
      have hAv2_4 : 4 ≤ Av2.card := hAv2_4_of_in (by rcases hv2_to_r with h | h; exact Or.inl (by rw [h]; simp [X, hrT]); exact Or.inr (by rw [h]; simp [X, hrT]))
      by_cases h12 : otherEnd G v₁ v1a = v₂ ∨ otherEnd G v₁ v1b = v₂
      · have hAv1_4 : 4 ≤ Av1.card := hAv1_4_of_in (by rcases h12 with h | h; exact Or.inl (by rw [h]; simp [X]); exact Or.inr (by rw [h]; simp [X]))
        have h2_to_1 : otherEnd G v₂ v2a = v₁ ∨ otherEnd G v₂ v2b = v₁ := by
          rcases h12 with h | h
          · have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv₁.1; omega) hv1a
            have hpa : G.Adj v₂ (otherPrev G v₁ v1a) := h ▸ otherDart_adj G hv1a
            have hpt : tLen G v₂ (otherPrev G v₁ v1a) = 2 := by
              rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hv₁.1; omega) hv1a, hv1at]
            rcases hv2_all _ hpa with hp | hp | hp
            · left; rw [← hp, ← h]; exact congrArg Prod.fst ho
            · right; rw [← hp, ← h]; exact congrArg Prod.fst ho
            · rw [hp, hv20t] at hpt; omega
          · have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv₁.1; omega) hv1b
            have hpa : G.Adj v₂ (otherPrev G v₁ v1b) := h ▸ otherDart_adj G hv1b
            have hpt : tLen G v₂ (otherPrev G v₁ v1b) = 2 := by
              rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hv₁.1; omega) hv1b, hv1bt]
            rcases hv2_all _ hpa with hp | hp | hp
            · left; rw [← hp, ← h]; exact congrArg Prod.fst ho
            · right; rw [← hp, ← h]; exact congrArg Prod.fst ho
            · rw [hp, hv20t] at hpt; omega
        have hAv2_u : Av2 = Finset.univ := by
          apply Finset.eq_univ_of_forall; intro c
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_, ?_⟩
          · intro hout; rcases hv2_to_r with ha | hb <;> rcases h2_to_1 with h1a | h1b
            · exact absurd (by rw [ha]; simp [X, hrT]) hout
            · exact absurd (by rw [ha]; simp [X, hrT]) hout
            · exact absurd (by rw [h1a]; simp [X]) hout
            · exact absurd (hb.symm.trans h1b) (fun h => hv1_notT (h ▸ hrT))
          · intro hout; rcases hv2_to_r with ha | hb <;> rcases h2_to_1 with h1a | h1b
            · exact absurd (ha.symm.trans h1a) (fun h => hv1_notT (h ▸ hrT))
            · exact absurd (by rw [h1b]; simp [X]) hout
            · exact absurd (by rw [hb]; simp [X, hrT]) hout
            · exact absurd (by rw [hb]; simp [X, hrT]) hout
        obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four hAv1_4
        have hLr : 2 ≤ ((nonAdjSet x_r).erase z).card := by
          have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) z; omega
        have hM4 := strongPath_union_ge_four hMsp hLr
        obtain ⟨cw, hcw_adj, hcwU⟩ := fin5_inter_nonempty
          (by rw [card_adjSet]; omega : 6 ≤ (adjSet z).card + (((nonAdjSet x_r).erase z).biUnion M).card)
        obtain ⟨cr, hcrE, hcwM⟩ := Finset.mem_biUnion.mp hcwU
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        have hcw_z : (cycleGraph 5).Adj cw z := (mem_adjSet.mp hcw_adj).symm
        have hrem : 1 ≤ ((adjSet cw).erase z).card := by
          rw [Finset.card_erase_of_mem (mem_adjSet.mpr hcw_z), card_adjSet]
        obtain ⟨cv1, hcv1E⟩ := Finset.card_pos.mp hrem
        obtain ⟨hcv1_nez, hcv1_adj⟩ := Finset.mem_erase.mp hcv1E
        obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp (hz cv1 hcv1_nez)).2
        obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp (hAv2_u.symm ▸ Finset.mem_univ z)).2
        exact hglue cr cw cv1 z hcr_na hcwM (mem_adjSet.mp hcv1_adj) hcw_z
          (fun hout => absurd (by rw [hr2]; simp [X]) hout) (fun h => absurd h hr1) (fun _ => hcr_ne)
          h1a h1b h2a h2b (fun _ => hcv1_nez)
      · have hImg1 : 4 ≤ (adjImage Av1).card := card_adj_image_ge_four hAv1_3
        obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four hImg1
        obtain ⟨cv2, hcv2, hcv2_na⟩ := fin5_inter_nonempty
          (by rw [card_nonAdjSet]; omega : 6 ≤ Av2.card + (nonAdjSet z).card)
        have hLr : 2 ≤ ((nonAdjSet x_r).erase cv2).card := by
          have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) cv2; omega
        have hM4 := strongPath_union_ge_four hMsp hLr
        obtain ⟨cw, hcw_adj, hcwU⟩ := fin5_inter_nonempty
          (by rw [card_adjSet]; omega : 6 ≤ (adjSet cv2).card + (((nonAdjSet x_r).erase cv2).biUnion M).card)
        obtain ⟨cr, hcrE, hcwM⟩ := Finset.mem_biUnion.mp hcwU
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        have hcw_nez : cw ≠ z := fun h => (mem_nonAdjSet.mp hcv2_na) (h ▸ mem_adjSet.mp hcw_adj).symm
        obtain ⟨cv1, hcv1, hcv1_adj⟩ := mem_adjImage.mp (hz cw hcw_nez)
        obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hcv1).2
        obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hcv2).2
        exact hglue cr cw cv1 cv2 hcr_na hcwM hcv1_adj.symm (mem_adjSet.mp hcw_adj).symm
          (fun hout => absurd (by rw [hr2]; simp [X]) hout) (fun h => absurd h hr1) (fun _ => hcr_ne)
          h1a h1b h2a h2b (fun h => absurd h h12)
    · -- r's 2-thread leaves X! Aw = M((nonAdjSet x_r).erase (ef r y2r)) has size ≥ 4!
      have hLr : 2 ≤ ((nonAdjSet x_r).erase (ef r y2r)).card := by
        have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) (ef r y2r); omega
      let Aw := ((nonAdjSet x_r).erase (ef r y2r)).biUnion M
      have hAw4 : 4 ≤ Aw.card := strongPath_union_ge_four hMsp hLr
      by_cases h12 : otherEnd G v₁ v1a = v₂ ∨ otherEnd G v₁ v1b = v₂
      · have hAv1_4 : 4 ≤ Av1.card := hAv1_4_of_in (by rcases h12 with h | h; exact Or.inl (by rw [h]; simp [X]); exact Or.inr (by rw [h]; simp [X]))
        have hAv2_4 : 4 ≤ Av2.card := hAv2_4_of_in (h12_v2_in h12)
        obtain ⟨cw, hcwU, cv1, hcv1, cv2, hcv2, hne_c, ha1, ha2⟩ :=
          exists_distinct_adj_targets (by omega : 3 ≤ Aw.card) hAv1_4 (by omega : 3 ≤ Av2.card)
        obtain ⟨cr, hcrE, hcwM⟩ := Finset.mem_biUnion.mp hcwU
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hcv1).2
        obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hcv2).2
        exact hglue cr cw cv1 cv2 hcr_na hcwM ha1 ha2 (fun _ => hcr_ne)
          (fun h => absurd h hr1) (fun h => absurd h hr2) h1a h1b h2a h2b (fun _ => hne_c)
      · obtain ⟨cw, hcwU, hcw1, hcw2⟩ := fin5_three_inter_nonempty hAw4
          (card_adj_image_ge_four hAv1_3) (by have := card_adj_image_ge_four hAv2_3; omega : 3 ≤ (adjImage Av2).card)
        obtain ⟨cr, hcrE, hcwM⟩ := Finset.mem_biUnion.mp hcwU
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        obtain ⟨cv1, hcv1, ha1⟩ := mem_adjImage.mp hcw1
        obtain ⟨cv2, hcv2, ha2⟩ := mem_adjImage.mp hcw2
        obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hcv1).2
        obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hcv2).2
        exact hglue cr cw cv1 cv2 hcr_na hcwM ha1.symm ha2.symm (fun _ => hcr_ne)
          (fun h => absurd h hr1) (fun h => absurd h hr2) h1a h1b h2a h2b (fun h => absurd h h12)

end PentagonThreeCycle
