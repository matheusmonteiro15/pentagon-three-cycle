module

public import PentagonThreeCycle.HomC5Hubs

/-!
# Hub Reduction H3: Forbidden `(2, 0, 0)`-Hubs

Proves `no_H3`: in a minimum counterexample `MinC5 G`, no `(2, 0, 0)`-vertex `w` is `0`-adjacent
to two distinct vertices `v₁, v₂` each of which is either `(2, 2, 0)` or semi-bad `(2, 1, 0)`.
-/

@[expose] public section

open SimpleGraph
open scoped Classical

namespace PentagonThreeCycle

/-- Helper: extract the two `0`-threads of a `(2, 0, 0)`-vertex `w` given two distinct `0`-neighbours `v₁, v₂`. -/
lemma extract_200_at {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v₁ v₂ : V}
    (hw : is200 G w) (hv₁3 : 3 ≤ G.degree v₁) (hv₂3 : 3 ≤ G.degree v₂)
    (hne12 : v₁ ≠ v₂) (hw1 : G.Adj w v₁) (hw2 : G.Adj w v₂) :
    ∃ w2 : V, G.Adj w w2 ∧ tLen G w w2 = 2 ∧ w2 ≠ v₁ ∧ w2 ≠ v₂ ∧
      ∀ y, G.Adj w y → y = w2 ∨ y = v₁ ∨ y = v₂ := by
  obtain ⟨w2, w0a, w0b, hw2d, _, _, hwt2, _, _, _, hne2a, hne2b, hw_all⟩ := extract_200 hM hw
  have htw1 : tLen G w v₁ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw1).mpr hv₁3
  have htw2 : tLen G w v₂ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw2).mpr hv₂3
  have hv1_in : v₁ = w0a ∨ v₁ = w0b := by
    rcases hw_all v₁ hw1 with h | h | h; rw [h, hwt2] at htw1; omega; exact Or.inl h; exact Or.inr h
  have hv2_in : v₂ = w0a ∨ v₂ = w0b := by
    rcases hw_all v₂ hw2 with h | h | h; rw [h, hwt2] at htw2; omega; exact Or.inl h; exact Or.inr h
  refine ⟨w2, hw2d, hwt2, fun h => by rw [h, htw1] at hwt2; omega,
    fun h => by rw [h, htw2] at hwt2; omega, fun y hy => ?_⟩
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

/-- Helper: two neighbours of `w` in a triangle-free graph are non-adjacent. -/
lemma not_adj_of_common_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v₁ v₂ : V}
    (hne12 : v₁ ≠ v₂) (hw1 : G.Adj w v₁) (hw2 : G.Adj w v₂) : ¬ G.Adj v₁ v₂ := fun h12 => by
  have hnew1 : w ≠ v₁ := G.ne_of_adj hw1
  have hnew2 : w ≠ v₂ := G.ne_of_adj hw2
  have htri : ¬ G.CliqueFree 3 := by
    rw [SimpleGraph.CliqueFree]; push Not
    refine ⟨{w, v₁, v₂}, ?_, by rw [Finset.card_insert_of_notMem (by simp [hnew1, hnew2]), Finset.card_pair hne12]⟩
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hw1
    · exact hw2
    · exact hw1.symm
    · exact absurd rfl hab
    · exact h12
    · exact hw2.symm
    · exact h12.symm
    · exact absurd rfl hab
  exact htri hM.triFree

/-- Helper: if a `2`-thread from `a` enters `compB G hM r` (`is211 G r`), its endpoint MUST be `r`. -/
lemma otherEnd_t2_eq_root_of_mem_compB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {r a y : V}
    (hr : is211 G r) (ha3 : 3 ≤ G.degree a) (hay : G.Adj a y) (ht2 : tLen G a y = 2)
    (hin : otherEnd G a y ∈ compB G hM r) : otherEnd G a y = r := by
  by_contra hner
  have h111 := activeB_erase_root_111 hM hr (Finset.mem_erase.mpr ⟨hner, hin⟩)
  have hpr_adj : G.Adj (otherEnd G a y) (otherPrev G a y) := otherDart_adj G hay
  have hpr_t2 : tLen G (otherEnd G a y) (otherPrev G a y) = 2 := by
    rw [tLen_otherDart G hM.minDeg_ge_two ha3 hay, ht2]
  have := tLen_eq_one_of_is111 hM h111 hpr_adj; omega

/-- **H3a:** `w = (2, 0, 0)` cannot be adjacent to two `(2, 2, 0)`-vertices. -/
theorem no_H3_220_220 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v₁ v₂ : V}
    (hw : is200 G w) (hv₁ : is220 G v₁) (hv₂ : is220 G v₂)
    (hne12 : v₁ ≠ v₂) (hw1 : G.Adj w v₁) (hw2 : G.Adj w v₂) : False := by
  have hnew1 : w ≠ v₁ := G.ne_of_adj hw1
  have hnew2 : w ≠ v₂ := G.ne_of_adj hw2
  obtain ⟨w2, hw2d, hwt2, _, _, hw_all⟩ :=
    extract_200_at hM hw (by have := hv₁.1; omega) (by have := hv₂.1; omega) hne12 hw1 hw2
  obtain ⟨v1a, v1b, v10, hv1a, hv1b, _, hv1at, hv1bt, _, _, _, _, hv1_all⟩ := extract_220 hM hv₁
  obtain ⟨v2a, v2b, v20, hv2a, hv2b, _, hv2at, hv2bt, _, _, _, _, hv2_all⟩ := extract_220 hM hv₂
  have htw1 : tLen G w v₁ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw1).mpr (by have := hv₁.1; omega)
  have htw2 : tLen G w v₂ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw2).mpr (by have := hv₂.1; omega)
  have ht1w : tLen G v₁ w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv₁.1; omega) hw1.symm).mpr (by have := hw.1; omega)
  have ht2w : tLen G v₂ w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv₂.1; omega) hw2.symm).mpr (by have := hw.1; omega)
  have hv10_eq : v10 = w := by
    rcases hv1_all w hw1.symm with h | h | h
    · rw [h, hv1at] at ht1w; omega
    · rw [h, hv1bt] at ht1w; omega
    · exact h.symm
  have hv20_eq : v20 = w := by
    rcases hv2_all w hw2.symm with h | h | h
    · rw [h, hv2at] at ht2w; omega
    · rw [h, hv2bt] at ht2w; omega
    · exact h.symm
  let X : Finset V := {w, v₁, v₂}
  have hX : X ⊆ V3 G := by
    intro x hx; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_V3 G).mpr (by have := hw.1; omega)
    · exact (mem_V3 G).mpr (by have := hv₁.1; omega)
    · exact (mem_V3 G).mpr (by have := hv₂.1; omega)
  obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨w, by simp [X]⟩
  let ef := extF hM hX f
  let Aw := (Finset.univ : Finset (Fin 5)).erase (ef w w2)
  let Av1 := Finset.univ.filter (fun c : Fin 5 =>
    (otherEnd G v₁ v1a ∉ X → c ≠ ef v₁ v1a) ∧ (otherEnd G v₁ v1b ∉ X → c ≠ ef v₁ v1b))
  let Av2 := Finset.univ.filter (fun c : Fin 5 =>
    (otherEnd G v₂ v2a ∉ X → c ≠ ef v₂ v2a) ∧ (otherEnd G v₂ v2b ∉ X → c ≠ ef v₂ v2b))
  have hAw4 : 4 ≤ Aw.card := by
    dsimp only [Aw]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hAv1_3 : 3 ≤ Av1.card := by
    have hsub : ((Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a)).erase (ef v₁ v1b) ⊆ Av1 := fun c hc => by
      obtain ⟨hb, ha⟩ := Finset.mem_erase.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp ha).1, fun _ => hb⟩
    have h1 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    have h2 := card_erase_ge (A := Finset.univ) (ef v₁ v1a)
    have h3 := card_erase_ge (A := (Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a)) (ef v₁ v1b)
    have h4 := Finset.card_le_card hsub; omega
  have hAv2_3 : 3 ≤ Av2.card := by
    have hsub : ((Finset.univ : Finset (Fin 5)).erase (ef v₂ v2a)).erase (ef v₂ v2b) ⊆ Av2 := fun c hc => by
      obtain ⟨hb, ha⟩ := Finset.mem_erase.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp ha).1, fun _ => hb⟩
    have h1 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    have h2 := card_erase_ge (A := Finset.univ) (ef v₂ v2a)
    have h3 := card_erase_ge (A := (Finset.univ : Finset (Fin 5)).erase (ef v₂ v2a)) (ef v₂ v2b)
    have h4 := Finset.card_le_card hsub; omega
  have hfinish : ∀ cw ∈ Aw, ∀ cv1 ∈ Av1, ∀ cv2 ∈ Av2,
      (cycleGraph 5).Adj cw cv1 → (cycleGraph 5).Adj cw cv2 →
      ((otherEnd G v₁ v1a = v₂ ∨ otherEnd G v₁ v1b = v₂) → cv1 ≠ cv2) → False := by
    intro cw hcw cv1 hcv1 cv2 hcv2 ha1 ha2 h12
    have hcw_ne : cw ≠ ef w w2 := (Finset.mem_erase.mp hcw).1
    obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hcv1).2
    obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hcv2).2
    have hne_w1 : cw ≠ cv1 := (cycleGraph 5).ne_of_adj ha1
    have hne_w2 : cw ≠ cv2 := (cycleGraph 5).ne_of_adj ha2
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
        · rw [hp, hv10_eq, ht1w] at hpt; omega
      · have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv₂.1; omega) hv2b
        have hpa : G.Adj v₁ (otherPrev G v₂ v2b) := h ▸ otherDart_adj G hv2b
        have hpt : tLen G v₁ (otherPrev G v₂ v2b) = 2 := by
          rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hv₂.1; omega) hv2b, hv2bt]
        rcases hv1_all _ hpa with hp | hp | hp
        · left; rw [← hp, ← h]; exact congrArg Prod.fst ho
        · right; rw [← hp, ← h]; exact congrArg Prod.fst ho
        · rw [hp, hv10_eq, ht1w] at hpt; omega
    let cX : V → Fin 5 := fun x => if x = w then cw else if x = v₁ then cv1 else cv2
    refine hM.no_extend_on_X hX f cX ?_ ?_
    · intro u hu y huy hend
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu hend
      rcases hu with hu | hu | hu <;> subst u
      · rcases hw_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, ↓reduceIte, hwt2, threadCompat]
          rcases hend with h | h | h
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · simp only [h, hnew1.symm, ↓reduceIte]; exact hne_w1
          · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact hne_w2
        · rw [htw1, otherEnd_of_tLen_zero G htw1]; simp only [cX, ↓reduceIte, hnew1.symm, threadCompat]; exact ha1
        · rw [htw2, otherEnd_of_tLen_zero G htw2]; simp only [cX, ↓reduceIte, hnew2.symm, hne12.symm, threadCompat]; exact ha2
      · rcases hv1_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, hnew1.symm, ↓reduceIte, hv1at, threadCompat]
          rcases hend with h | h | h
          · simp only [h, ↓reduceIte]; exact hne_w1.symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact h12 (Or.inl h)
        · simp only [cX, hnew1.symm, ↓reduceIte, hv1bt, threadCompat]
          rcases hend with h | h | h
          · simp only [h, ↓reduceIte]; exact hne_w1.symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact h12 (Or.inr h)
        · rw [hv10_eq, ht1w, otherEnd_of_tLen_zero G ht1w]; simp only [cX, hnew1.symm, ↓reduceIte, threadCompat]; exact ha1.symm
      · rcases hv2_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2at, threadCompat]
          rcases hend with h | h | h
          · simp only [h, ↓reduceIte]; exact hne_w2.symm
          · simp only [h, hnew1.symm, ↓reduceIte]; exact (h12 (h12_symm (Or.inl h))).symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
        · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2bt, threadCompat]
          rcases hend with h | h | h
          · simp only [h, ↓reduceIte]; exact hne_w2.symm
          · simp only [h, hnew1.symm, ↓reduceIte]; exact (h12 (h12_symm (Or.inr h))).symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
        · rw [hv20_eq, ht2w, otherEnd_of_tLen_zero G ht2w]; simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, threadCompat]; exact ha2.symm
    · intro u hu y huy hout
      rw [← extF_eq hM hX f hu huy hout]
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu <;> subst u
      · simp only [cX, ↓reduceIte]
        rcases hw_all y huy with hy | hy | hy <;> subst y
        · simp only [hwt2, threadCompat]; exact hcw_ne
        · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw1]; simp [X]
        · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw2]; simp [X]
      · simp only [cX, hnew1.symm, ↓reduceIte]
        rcases hv1_all y huy with hy | hy | hy <;> subst y
        · simp only [hv1at, threadCompat]; exact h1a hout
        · simp only [hv1bt, threadCompat]; exact h1b hout
        · exfalso; apply hout; rw [hv10_eq, otherEnd_of_tLen_zero G ht1w]; simp [X]
      · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte]
        rcases hv2_all y huy with hy | hy | hy <;> subst y
        · simp only [hv2at, threadCompat]; exact h2a hout
        · simp only [hv2bt, threadCompat]; exact h2b hout
        · exfalso; apply hout; rw [hv20_eq, otherEnd_of_tLen_zero G ht2w]; simp [X]
  by_cases h12 : otherEnd G v₁ v1a = v₂ ∨ otherEnd G v₁ v1b = v₂
  · have hAv1_4 : 4 ≤ Av1.card := by
      rcases h12 with ha | hb
      · have hsub : (Finset.univ : Finset (Fin 5)).erase (ef v₁ v1b) ⊆ Av1 := fun c hc =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun h => absurd (by rw [ha]; simp [X]) h, fun _ => (Finset.mem_erase.mp hc).1⟩
        have h1 : ((Finset.univ : Finset (Fin 5)).erase (ef v₁ v1b)).card = 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_card hsub; omega
      · have hsub : (Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a) ⊆ Av1 := fun c hc =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp hc).1, fun h => absurd (by rw [hb]; simp [X]) h⟩
        have h1 : ((Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a)).card = 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_card hsub; omega
    obtain ⟨cw, hcw, cv1, hcv1, cv2, hcv2, hne_c, ha1, ha2⟩ :=
      exists_distinct_adj_targets (by omega : 3 ≤ Aw.card) hAv1_4 hAv2_3
    exact hfinish cw hcw cv1 hcv1 cv2 hcv2 ha1 ha2 (fun _ => hne_c)
  · obtain ⟨cw, hcw, hcw1, hcw2⟩ := fin5_three_inter_nonempty hAw4
      (card_adj_image_ge_four hAv1_3) (by have := card_adj_image_ge_four hAv2_3; omega : 3 ≤ (adjImage Av2).card)
    obtain ⟨cv1, hcv1, ha1⟩ := mem_adjImage.mp hcw1
    obtain ⟨cv2, hcv2, ha2⟩ := mem_adjImage.mp hcw2
    exact hfinish cw hcw cv1 hcv1 cv2 hcv2 ha1.symm ha2.symm (fun h => absurd h h12)

/-- **H3b:** `w = (2, 0, 0)` cannot be adjacent to a `(2, 2, 0)`-vertex `v₁` and a semi-bad `(2, 1, 0)`-vertex `v₂`. -/
theorem no_H3_220_sb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v₁ v₂ : V}
    (hw : is200 G w) (hv₁ : is220 G v₁) (hv₂ : isSemiBad210 G hM v₂)
    (hne12 : v₁ ≠ v₂) (hw1 : G.Adj w v₁) (hw2 : G.Adj w v₂) : False := by
  have hnew1 : w ≠ v₁ := G.ne_of_adj hw1
  have hnew2 : w ≠ v₂ := G.ne_of_adj hw2
  obtain ⟨w2, hw2d, hwt2, _, _, hw_all⟩ :=
    extract_200_at hM hw (by have := hv₁.1; omega) (by have := hv₂.1.1; omega) hne12 hw1 hw2
  obtain ⟨v1a, v1b, v10, hv1a, hv1b, _, hv1at, hv1bt, _, _, _, _, hv1_all⟩ := extract_220 hM hv₁
  obtain ⟨v2_2, v2_1, v2_0, hv2_2, hv2_1, _, hv2_2t, hv2_1t, _, _, _, _, hv2_all⟩ := extract_210 hM hv₂.1
  have htw1 : tLen G w v₁ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw1).mpr (by have := hv₁.1; omega)
  have htw2 : tLen G w v₂ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw2).mpr (by have := hv₂.1.1; omega)
  have ht1w : tLen G v₁ w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv₁.1; omega) hw1.symm).mpr (by have := hw.1; omega)
  have ht2w : tLen G v₂ w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv₂.1.1; omega) hw2.symm).mpr (by have := hw.1; omega)
  have hv10_eq : v10 = w := by
    rcases hv1_all w hw1.symm with h | h | h
    · rw [h, hv1at] at ht1w; omega
    · rw [h, hv1bt] at ht1w; omega
    · exact h.symm
  have hv20_eq : v2_0 = w := by
    rcases hv2_all w hw2.symm with h | h | h
    · rw [h, hv2_2t] at ht2w; omega
    · rw [h, hv2_1t] at ht2w; omega
    · exact h.symm
  have hw_notVB : w ∉ VB G := not_mem_VB_of_tLen_zero hM hw1 htw1
  have hv1_notVB : v₁ ∉ VB G := not_mem_VB_of_tLen_zero hM hw1.symm ht1w
  have hv2_notVB : v₂ ∉ VB G := not_mem_VB_of_tLen_zero hM hw2.symm ht2w
  have hv2_heavy : isHeavyDart G hM v₂ v2_1 := by
    obtain ⟨yh, hyh⟩ := hv₂.2
    rcases hv2_all yh hyh.1 with rfl | rfl | rfl
    · have := hyh.2.1; omega
    · exact hyh
    · have := hyh.2.1; omega
  obtain ⟨r, hr211, huv2_in, hyv2_adj, hyv2_t1, hyv2_end, hv2_notT⟩ :=
    heavyDart_exit hM (by have := hv₂.1.1; omega) hv2_notVB hv2_heavy
  let T := compB G hM r
  let uv2 := otherEnd G v₂ v2_1
  let yv2 := otherPrev G v₂ v2_1
  have hw_notT : w ∉ T := fun h => hw_notVB (compB_subset_VB G hM r h)
  have hv1_notT : v₁ ∉ T := fun h => hv1_notVB (compB_subset_VB G hM r h)
  obtain ⟨_, _, y2r, _, _, hy2r, _, _, hy2r_t, _, _, _, _⟩ := extract_211_darts hM hr211
  have hrT : r ∈ T := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr211))
  have hy2r_notT : otherEnd G r y2r ∉ T := otherEnd_t2_not_mem_compB hM hr211 hy2r hy2r_t
  let X : Finset V := insert w (insert v₁ (insert v₂ T))
  have hX : X ⊆ V3 G := by
    intro x hx; simp only [X, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hxT
    · exact (mem_V3 G).mpr (by have := hw.1; omega)
    · exact (mem_V3 G).mpr (by have := hv₁.1; omega)
    · exact (mem_V3 G).mpr (by have := hv₂.1.1; omega)
    · exact VB_subset_V3 G (compB_subset_VB G hM r hxT)
  obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨w, by simp [X]⟩
  let ef := extF hM hX f
  obtain ⟨x_r, M, hMsp, hText⟩ :=
    activeTree_one_exit hM hr211 uv2 yv2 huv2_in hyv2_adj hyv2_t1 (hyv2_end.symm ▸ hv2_notT) ef
  let Av1 := Finset.univ.filter (fun c : Fin 5 =>
    (otherEnd G v₁ v1a ∉ X → c ≠ ef v₁ v1a) ∧ (otherEnd G v₁ v1b ∉ X → c ≠ ef v₁ v1b))
  have hAv1_3 : 3 ≤ Av1.card := by
    have hsub : ((Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a)).erase (ef v₁ v1b) ⊆ Av1 := fun c hc => by
      obtain ⟨hb, ha⟩ := Finset.mem_erase.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp ha).1, fun _ => hb⟩
    have h1 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    have h2 := card_erase_ge (A := Finset.univ) (ef v₁ v1a)
    have h3 := card_erase_ge (A := (Finset.univ : Finset (Fin 5)).erase (ef v₁ v1a)) (ef v₁ v1b)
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
  -- Symmetry helpers for 2-threads into v₁ (which has cntLen 2 = 2)!
  have hv2_to_v1_in : otherEnd G v₂ v2_2 = v₁ → (otherEnd G v₁ v1a = v₂ ∨ otherEnd G v₁ v1b = v₂) := fun h => by
    have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv₂.1.1; omega) hv2_2
    have hpa : G.Adj v₁ (otherPrev G v₂ v2_2) := h ▸ otherDart_adj G hv2_2
    have hpt : tLen G v₁ (otherPrev G v₂ v2_2) = 2 := by
      rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hv₂.1.1; omega) hv2_2, hv2_2t]
    rcases hv1_all _ hpa with hp | hp | hp
    · left; rw [← hp, ← h]; exact congrArg Prod.fst ho
    · right; rw [← hp, ← h]; exact congrArg Prod.fst ho
    · rw [hp, hv10_eq, ht1w] at hpt; omega
  have hr_to_v1_in : otherEnd G r y2r = v₁ → (otherEnd G v₁ v1a = r ∨ otherEnd G v₁ v1b = r) := fun h => by
    have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hr211.1; omega) hy2r
    have hpa : G.Adj v₁ (otherPrev G r y2r) := h ▸ otherDart_adj G hy2r
    have hpt : tLen G v₁ (otherPrev G r y2r) = 2 := by
      rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hr211.1; omega) hy2r, hy2r_t]
    rcases hv1_all _ hpa with hp | hp | hp
    · left; rw [← hp, ← h]; exact congrArg Prod.fst ho
    · right; rw [← hp, ← h]; exact congrArg Prod.fst ho
    · rw [hp, hv10_eq, ht1w] at hpt; omega
  -- Glue helper!
  have hglue : ∀ (cr cw cv1 cv2 : Fin 5),
      cr ∈ nonAdjSet x_r → cv2 ∈ M cr → cv1 ∈ Av1 →
      (cycleGraph 5).Adj cw cv1 → (cycleGraph 5).Adj cw cv2 →
      (otherEnd G w w2 ∉ X → cw ≠ ef w w2) →
      (otherEnd G w w2 = r → cw ≠ cr) →
      (otherEnd G r y2r ∉ X → cr ≠ ef r y2r) →
      (otherEnd G r y2r = w → cr ≠ cw) →
      (otherEnd G r y2r = v₁ → cr ≠ cv1) →
      (otherEnd G r y2r = v₂ → cr ≠ cv2) →
      (otherEnd G v₂ v2_2 ∉ X → cv2 ≠ ef v₂ v2_2) →
      (otherEnd G v₂ v2_2 = v₁ → cv2 ≠ cv1) →
      (otherEnd G v₂ v2_2 = r → cv2 ≠ cr) →
      False := by
    intro cr cw cv1 cv2 hcr_na hcv2M hcv1 ha1 ha2 hw_ext hw_r hr_ext hr_w hr_v1 hr_v2 hv2_ext hv2_v1 hv2_r
    obtain ⟨cT, hcr, hcuv2, hTint, hText'⟩ := hText cr hcr_na cv2 hcv2M
    obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hcv1).2
    let cX : V → Fin 5 := fun x => if x = w then cw else if x = v₁ then cv1 else if x = v₂ then cv2 else cT x
    have hT_cX : ∀ u ∈ T, cX u = cT u := fun u hu => by
      have huw : u ≠ w := fun h => hw_notT (h ▸ hu)
      have hu1 : u ≠ v₁ := fun h => hv1_notT (h ▸ hu)
      have hu2 : u ≠ v₂ := fun h => hv2_notT (h ▸ hu)
      simp only [cX, huw, hu1, hu2, ↓reduceIte]
    have hne_w1 : cw ≠ cv1 := (cycleGraph 5).ne_of_adj ha1
    have hne_w2 : cw ≠ cv2 := (cycleGraph 5).ne_of_adj ha2
    refine hM.no_extend_on_X hX f cX ?_ ?_
    · intro u hu y huy hend
      simp only [X, Finset.mem_insert] at hu
      rcases hu with hu | hu | hu | huT
      · subst u
        rcases hw_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, ↓reduceIte, hwt2, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | h | hT
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · simp only [h, hnew1.symm, ↓reduceIte]; exact hne_w1
          · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact hne_w2
          · have her := otherEnd_t2_eq_root_of_mem_compB hM hr211 (by have := hw.1; omega) huy hwt2 hT
            rw [her, show (if r = w then cw else if r = v₁ then cv1 else if r = v₂ then cv2 else cT r) = cT r from hT_cX r hrT, hcr]
            exact hw_r her
        · rw [htw1, otherEnd_of_tLen_zero G htw1]; simp only [cX, ↓reduceIte, hnew1.symm, threadCompat]; exact ha1
        · rw [htw2, otherEnd_of_tLen_zero G htw2]; simp only [cX, ↓reduceIte, hnew2.symm, hne12.symm, threadCompat]; exact ha2
      · subst u
        rcases hv1_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, hnew1.symm, ↓reduceIte, hv1at, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | h | hT
          · simp only [h, ↓reduceIte]; exact hne_w1.symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]
            exact (hv2_v1 (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1; omega) huy hv1at h hv₂.1.2.1 hv2_2 hv2_2t).2).symm
          · have her := otherEnd_t2_eq_root_of_mem_compB hM hr211 (by have := hv₁.1; omega) huy hv1at hT
            rw [her, show (if r = w then cw else if r = v₁ then cv1 else if r = v₂ then cv2 else cT r) = cT r from hT_cX r hrT, hcr]
            exact (hr_v1 (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1; omega) huy hv1at her hr211.2.1 hy2r hy2r_t).2).symm
        · simp only [cX, hnew1.symm, ↓reduceIte, hv1bt, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | h | hT
          · simp only [h, ↓reduceIte]; exact hne_w1.symm
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]
            exact (hv2_v1 (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1; omega) huy hv1bt h hv₂.1.2.1 hv2_2 hv2_2t).2).symm
          · have her := otherEnd_t2_eq_root_of_mem_compB hM hr211 (by have := hv₁.1; omega) huy hv1bt hT
            rw [her, show (if r = w then cw else if r = v₁ then cv1 else if r = v₂ then cv2 else cT r) = cT r from hT_cX r hrT, hcr]
            exact (hr_v1 (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1; omega) huy hv1bt her hr211.2.1 hy2r hy2r_t).2).symm
        · rw [hv10_eq, ht1w, otherEnd_of_tLen_zero G ht1w]; simp only [cX, hnew1.symm, ↓reduceIte, threadCompat]; exact ha1.symm
      · subst u
        rcases hv2_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2_2t, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | h | hT
          · simp only [h, ↓reduceIte]; exact hne_w2.symm
          · simp only [h, hnew1.symm, ↓reduceIte]; exact hv2_v1 h
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · have her := otherEnd_t2_eq_root_of_mem_compB hM hr211 (by have := hv₂.1.1; omega) huy hv2_2t hT
            rw [her, show (if r = w then cw else if r = v₁ then cv1 else if r = v₂ then cv2 else cT r) = cT r from hT_cX r hrT, hcr]
            exact hv2_r her
        · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2_1t, threadCompat]
          rw [show (if otherEnd G v₂ v2_1 = w then cw else if otherEnd G v₂ v2_1 = v₁ then cv1 else if otherEnd G v₂ v2_1 = v₂ then cv2 else cT (otherEnd G v₂ v2_1)) =
            cT uv2 from hT_cX uv2 huv2_in]
          exact fun h => hcuv2 h.symm
        · rw [hv20_eq, ht2w, otherEnd_of_tLen_zero G ht2w]; simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, threadCompat]; exact ha2.symm
      · rw [hT_cX u huT]
        rcases compB_dart_tLen hM hr211 hy2r hy2r_t huT huy with ht1 | ⟨hur, hyr⟩
        · simp only [ht1, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with hw_e | hv1_e | hv2_e | hT_e
          · exact absurd hw_e (otherEnd_t1_ne_of_cnt0 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r huT))) huy ht1 (cnt1_eq_zero_of_is200 hM hw))
          · exact absurd hv1_e (otherEnd_t1_ne_of_cnt0 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r huT))) huy ht1 (cnt1_eq_zero_of_is220 hM hv₁))
          · simp only [cX, hv2_e, hnew2.symm, hne12.symm, ↓reduceIte]
            have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r huT)))
              huy ht1 hv2_e hv₂.1.2.2.1 hv2_1 hv2_1t
            rw [show u = uv2 from congrArg Prod.fst ho]; exact hcuv2
          · rw [hT_cX _ hT_e]; exact hTint u huT y huy ht1 hT_e
        · subst u; subst y
          simp only [hy2r_t, threadCompat, hcr]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with hw_e | hv1_e | hv2_e | hT_e
          · simp only [cX, hw_e, ↓reduceIte]; exact hr_w hw_e
          · simp only [cX, hv1_e, hnew1.symm, ↓reduceIte]; exact hr_v1 hv1_e
          · simp only [cX, hv2_e, hnew2.symm, hne12.symm, ↓reduceIte]; exact hr_v2 hv2_e
          · exact absurd hT_e hy2r_notT
    · intro u hu y huy hout
      rw [← extF_eq hM hX f hu huy hout]
      simp only [X, Finset.mem_insert] at hu
      rcases hu with hu | hu | hu | huT
      · subst u
        simp only [cX, ↓reduceIte]
        rcases hw_all y huy with hy | hy | hy <;> subst y
        · simp only [hwt2, threadCompat]; exact hw_ext hout
        · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw1]; simp [X]
        · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw2]; simp [X]
      · subst u
        simp only [cX, hnew1.symm, ↓reduceIte]
        rcases hv1_all y huy with hy | hy | hy <;> subst y
        · simp only [hv1at, threadCompat]; exact h1a hout
        · simp only [hv1bt, threadCompat]; exact h1b hout
        · exfalso; apply hout; rw [hv10_eq, otherEnd_of_tLen_zero G ht1w]; simp [X]
      · subst u
        simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte]
        rcases hv2_all y huy with hy | hy | hy <;> subst y
        · simp only [hv2_2t, threadCompat]; exact hv2_ext hout
        · exfalso; apply hout; simp [X, T, huv2_in]
        · exfalso; apply hout; rw [hv20_eq, otherEnd_of_tLen_zero G ht2w]; simp [X]
      · rw [hT_cX u huT]
        rcases compB_dart_tLen hM hr211 hy2r hy2r_t huT huy with ht1 | ⟨hur, hyr⟩
        · simp only [ht1, threadCompat]
          have houtT : otherEnd G u y ∉ T := fun h => hout (by simp [X, h])
          refine hText' u huT y huy ht1 houtT fun heq => hout ?_
          have h1 : u = uv2 := congrArg Prod.fst heq; have h2 : y = yv2 := congrArg Prod.snd heq
          subst u; subst y; rw [hyv2_end]; simp [X]
        · subst u; subst y
          simp only [hy2r_t, threadCompat, hcr]; exact hr_ext hout
  -- Case split on r's 2-thread destination: v₂, w, v₁, or external!
  by_cases hrv2 : otherEnd G r y2r = v₂
  · -- r -(2)- v₂! strongPath_self_avoid_ge_four gives |S2| ≥ 4 -> |adjImage S2| = 5!
    have hS2 := strongPath_self_avoid_ge_four hMsp (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x_r).card)
    have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    obtain ⟨cw, hcwE, hcw1⟩ := fin5_inter_nonempty
      (by have := card_adj_image_ge_four hAv1_3; omega : 6 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card + (adjImage Av1).card)
    obtain ⟨cv1, hcv1, ha1⟩ := mem_adjImage.mp hcw1
    obtain ⟨cv2, hcv2_adj, hcv2S⟩ := fin5_inter_nonempty
      (by rw [card_adjSet]; omega : 6 ≤ (adjSet cw).card + (Finset.univ.filter (fun cv : Fin 5 => ∃ cr ∈ nonAdjSet x_r, cr ≠ cv ∧ cv ∈ M cr)).card)
    obtain ⟨_, cr, hcr_na, hcr_ne, hcv2M⟩ := Finset.mem_filter.mp hcv2S
    have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hr211.1; omega) hy2r hy2r_t hrv2 hv₂.1.2.1 hv2_2 hv2_2t
    exact hglue cr cw cv1 cv2 hcr_na hcv2M hcv1 ha1.symm (mem_adjSet.mp hcv2_adj)
      (fun _ => (Finset.mem_erase.mp hcwE).1)
      (fun hwr => absurd ((otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2d hwt2 hwr hr211.2.1 hy2r hy2r_t).2.symm.trans hrv2) hnew2)
      (fun hout => absurd (by rw [hrv2]; simp [X]) hout)
      (fun h => absurd (hrv2.symm.trans h) hnew2.symm)
      (fun h => absurd (hrv2.symm.trans h) hne12.symm) (fun _ => hcr_ne)
      (fun hout => absurd (by rw [hsym.2]; simp [X, hrT]) hout)
      (fun h => absurd (hsym.2.symm.trans h) (fun heq => hv1_notT (heq ▸ hrT)))
      (fun _ => hcr_ne.symm)
  · by_cases hrw : otherEnd G r y2r = w
    · -- r -(2)- w! w has NO ext 2-thread!
      by_cases hv21 : otherEnd G v₂ v2_2 = v₁
      · have hAv1_4 : 4 ≤ Av1.card := hAv1_4_of_in (by rcases hv2_to_v1_in hv21 with h | h; exact Or.inl (by rw [h]; simp [X]); exact Or.inr (by rw [h]; simp [X]))
        obtain ⟨A, hA3, hAsub⟩ := exists_adjSet_subset_of_card_ge_four hAv1_4
        obtain ⟨cw, hcwA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have hLr : 2 ≤ ((nonAdjSet x_r).erase cw).card := by
          have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) cw; omega
        obtain ⟨cv2, hcv2U, cv1, hcv1, hne_c, ha2, ha1⟩ :=
          adjSet_hit_and_distinct (strongPath_union_ge_four hMsp hLr) (hAsub cw hcwA)
        obtain ⟨cr, hcrE, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hr211.1; omega) hy2r hy2r_t hrw hw.2.1 hw2d hwt2
        exact hglue cr cw cv1 cv2 hcr_na hcv2M hcv1 ha1 ha2
          (fun hout => absurd (by rw [hsym.2]; simp [X, hrT]) hout) (fun _ => hcr_ne.symm)
          (fun hout => absurd (by rw [hrw]; simp [X]) hout) (fun _ => hcr_ne)
          (fun h => absurd (hrw.symm.trans h) hnew1) (fun h => absurd h hrv2)
          (fun hout => absurd (by rw [hv21]; simp [X]) hout) (fun _ => hne_c)
          (fun h => absurd (hv21.symm.trans h) (fun heq => hv1_notT (heq ▸ hrT)))
      · -- ¬ (v₂ -(2)- v₁): pick cw ∈ adjImage Av1 ∩ nonAdjSet (ef v₂ v2_2)!
        obtain ⟨cw, hcw1, hcw_na⟩ := fin5_inter_nonempty
          (by rw [card_nonAdjSet]; have := card_adj_image_ge_four hAv1_3; omega : 6 ≤ (adjImage Av1).card + (nonAdjSet (ef v₂ v2_2)).card)
        obtain ⟨cv1, hcv1, ha1⟩ := mem_adjImage.mp hcw1
        have hLr : 2 ≤ ((nonAdjSet x_r).erase cw).card := by
          have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) cw; omega
        obtain ⟨cv2, hcv2_adj, hcv2U⟩ := fin5_inter_nonempty
          (by rw [card_adjSet]; have := strongPath_union_ge_four hMsp hLr; omega :
            6 ≤ (adjSet cw).card + (((nonAdjSet x_r).erase cw).biUnion M).card)
        obtain ⟨cr, hcrE, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        have hcv2_ne : cv2 ≠ ef v₂ v2_2 := fun h => (mem_nonAdjSet.mp hcw_na) (h ▸ (mem_adjSet.mp hcv2_adj).symm)
        have hsym := otherEnd_t2_symm_of_cnt1 hM (by have := hr211.1; omega) hy2r hy2r_t hrw hw.2.1 hw2d hwt2
        exact hglue cr cw cv1 cv2 hcr_na hcv2M hcv1 ha1.symm (mem_adjSet.mp hcv2_adj)
          (fun hout => absurd (by rw [hsym.2]; simp [X, hrT]) hout) (fun _ => hcr_ne.symm)
          (fun hout => absurd (by rw [hrw]; simp [X]) hout) (fun _ => hcr_ne)
          (fun h => absurd (hrw.symm.trans h) hnew1) (fun h => absurd h hrv2)
          (fun _ => hcv2_ne) (fun h => absurd h hv21)
          (fun h => absurd ((otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hr211.2.1 hy2r hy2r_t).2.symm.trans hrw) hnew2.symm)
    · by_cases hrv1 : otherEnd G r y2r = v₁
      · -- r -(2)- v₁! |Av1| ≥ 4! Pick cv1 ∈ Av1 ∩ nonAdjSet (ef w w2)!
        have hAv1_4 : 4 ≤ Av1.card := hAv1_4_of_in (by rcases hr_to_v1_in hrv1 with h | h; exact Or.inl (by rw [h]; simp [X, hrT]); exact Or.inr (by rw [h]; simp [X, hrT]))
        obtain ⟨cv1, hcv1, hcv1_na⟩ := fin5_inter_nonempty
          (by rw [card_nonAdjSet]; omega : 6 ≤ Av1.card + (nonAdjSet (ef w w2)).card)
        have hLr : 2 ≤ ((nonAdjSet x_r).erase cv1).card := by
          have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) cv1; omega
        let forb2 := if otherEnd G v₂ v2_2 = v₁ then cv1 else ef v₂ v2_2
        let S2 := (((nonAdjSet x_r).erase cv1).biUnion M).erase forb2
        have hS2_3 : 3 ≤ S2.card := by
          dsimp only [S2]; have h1 := strongPath_union_ge_four hMsp hLr
          have h2 := card_erase_ge (A := ((nonAdjSet x_r).erase cv1).biUnion M) forb2; omega
        obtain ⟨cw, hcw_adj, hcw2⟩ := fin5_inter_nonempty
          (by rw [card_adjSet]; have := card_adj_image_ge_four hS2_3; omega : 6 ≤ (adjSet cv1).card + (adjImage S2).card)
        obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
        obtain ⟨hcv2_ne, hcv2U⟩ := Finset.mem_erase.mp hcv2E
        obtain ⟨cr, hcrE, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        have hcw_ne : cw ≠ ef w w2 := fun h => (mem_nonAdjSet.mp hcv1_na) (h ▸ mem_adjSet.mp hcw_adj).symm
        exact hglue cr cw cv1 cv2 hcr_na hcv2M hcv1 (mem_adjSet.mp hcw_adj).symm ha2.symm
          (fun _ => hcw_ne)
          (fun hwr => absurd ((otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2d hwt2 hwr hr211.2.1 hy2r hy2r_t).2.symm.trans hrv1) hnew1)
          (fun hout => absurd (by rw [hrv1]; simp [X]) hout) (fun h => absurd h hrw) (fun _ => hcr_ne) (fun h => absurd h hrv2)
          (fun hout => by
            have hne : otherEnd G v₂ v2_2 ≠ v₁ := fun h => hout (by rw [h]; simp [X])
            simpa [forb2, hne] using hcv2_ne)
          (fun h => by simpa [forb2, h] using hcv2_ne)
          (fun h => absurd ((otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hr211.2.1 hy2r hy2r_t).2.symm.trans hrv1) hne12.symm)
      · -- r's 2-thread leaves X! U2 = M((nonAdjSet x_r).erase (ef r y2r)) has size ≥ 4!
        have hLr : 2 ≤ ((nonAdjSet x_r).erase (ef r y2r)).card := by
          have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) (ef r y2r); omega
        let U2 := ((nonAdjSet x_r).erase (ef r y2r)).biUnion M
        have hU2_4 : 4 ≤ U2.card := strongPath_union_ge_four hMsp hLr
        let Aw := (Finset.univ : Finset (Fin 5)).erase (ef w w2)
        have hAw4 : 4 ≤ Aw.card := by
          dsimp only [Aw]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        by_cases hv21 : otherEnd G v₂ v2_2 = v₁
        · have hAv1_4 : 4 ≤ Av1.card := hAv1_4_of_in (by rcases hv2_to_v1_in hv21 with h | h; exact Or.inl (by rw [h]; simp [X]); exact Or.inr (by rw [h]; simp [X]))
          obtain ⟨cw, hcw, cv1, hcv1, cv2, hcv2U, hne_c, ha1, ha2⟩ :=
            exists_distinct_adj_targets (by omega : 3 ≤ Aw.card) hAv1_4 (by omega : 3 ≤ U2.card)
          obtain ⟨cr, hcrE, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
          obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
          exact hglue cr cw cv1 cv2 hcr_na hcv2M hcv1 ha1 ha2 (fun _ => (Finset.mem_erase.mp hcw).1)
            (fun hwr => absurd (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2d hwt2 hwr hr211.2.1 hy2r hy2r_t).2 hrw)
            (fun _ => hcr_ne) (fun h => absurd h hrw) (fun h => absurd h hrv1) (fun h => absurd h hrv2)
            (fun hout => absurd (by rw [hv21]; simp [X]) hout) (fun _ => hne_c.symm)
            (fun h => absurd (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hr211.2.1 hy2r hy2r_t).2 hrv2)
        · let S2 := U2.erase (ef v₂ v2_2)
          have hS2_3 : 3 ≤ S2.card := by dsimp only [S2]; have := card_erase_ge (A := U2) (ef v₂ v2_2); omega
          obtain ⟨cw, hcw, hcw1, hcw2⟩ := fin5_three_inter_nonempty hAw4
            (card_adj_image_ge_four hAv1_3) (by have := card_adj_image_ge_four hS2_3; omega : 3 ≤ (adjImage S2).card)
          obtain ⟨cv1, hcv1, ha1⟩ := mem_adjImage.mp hcw1
          obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
          obtain ⟨hcv2_ne, hcv2U⟩ := Finset.mem_erase.mp hcv2E
          obtain ⟨cr, hcrE, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
          obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
          exact hglue cr cw cv1 cv2 hcr_na hcv2M hcv1 ha1.symm ha2.symm (fun _ => (Finset.mem_erase.mp hcw).1)
            (fun hwr => absurd (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2d hwt2 hwr hr211.2.1 hy2r hy2r_t).2 hrw)
            (fun _ => hcr_ne) (fun h => absurd h hrw) (fun h => absurd h hrv1) (fun h => absurd h hrv2)
            (fun _ => hcv2_ne) (fun h => absurd h hv21)
            (fun h => absurd (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hr211.2.1 hy2r hy2r_t).2 hrv2)

/-- **H3c:** `w = (2, 0, 0)` cannot be adjacent to two semi-bad `(2, 1, 0)`-vertices `v₁, v₂`. -/
theorem no_H3_sb_sb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v₁ v₂ : V}
    (hw : is200 G w) (hv₁ : isSemiBad210 G hM v₁) (hv₂ : isSemiBad210 G hM v₂)
    (hne12 : v₁ ≠ v₂) (hw1 : G.Adj w v₁) (hw2 : G.Adj w v₂) : False := by
  have hnew1 : w ≠ v₁ := G.ne_of_adj hw1
  have hnew2 : w ≠ v₂ := G.ne_of_adj hw2
  obtain ⟨w2, hw2d, hwt2, _, _, hw_all⟩ :=
    extract_200_at hM hw (by have := hv₁.1.1; omega) (by have := hv₂.1.1; omega) hne12 hw1 hw2
  obtain ⟨v1_2, v1_1, v1_0, hv1_2, hv1_1, _, hv1_2t, hv1_1t, _, _, _, _, hv1_all⟩ := extract_210 hM hv₁.1
  obtain ⟨v2_2, v2_1, v2_0, hv2_2, hv2_1, _, hv2_2t, hv2_1t, _, _, _, _, hv2_all⟩ := extract_210 hM hv₂.1
  have htw1 : tLen G w v₁ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw1).mpr (by have := hv₁.1.1; omega)
  have htw2 : tLen G w v₂ = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hw2).mpr (by have := hv₂.1.1; omega)
  have ht1w : tLen G v₁ w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv₁.1.1; omega) hw1.symm).mpr (by have := hw.1; omega)
  have ht2w : tLen G v₂ w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv₂.1.1; omega) hw2.symm).mpr (by have := hw.1; omega)
  have hv10_eq : v1_0 = w := by
    rcases hv1_all w hw1.symm with h | h | h
    · rw [h, hv1_2t] at ht1w; omega
    · rw [h, hv1_1t] at ht1w; omega
    · exact h.symm
  have hv20_eq : v2_0 = w := by
    rcases hv2_all w hw2.symm with h | h | h
    · rw [h, hv2_2t] at ht2w; omega
    · rw [h, hv2_1t] at ht2w; omega
    · exact h.symm
  have hw_notVB : w ∉ VB G := not_mem_VB_of_tLen_zero hM hw1 htw1
  have hv1_notVB : v₁ ∉ VB G := not_mem_VB_of_tLen_zero hM hw1.symm ht1w
  have hv2_notVB : v₂ ∉ VB G := not_mem_VB_of_tLen_zero hM hw2.symm ht2w
  have hv1_heavy : isHeavyDart G hM v₁ v1_1 := by
    obtain ⟨yh, hyh⟩ := hv₁.2
    rcases hv1_all yh hyh.1 with rfl | rfl | rfl
    · have := hyh.2.1; omega
    · exact hyh
    · have := hyh.2.1; omega
  have hv2_heavy : isHeavyDart G hM v₂ v2_1 := by
    obtain ⟨yh, hyh⟩ := hv₂.2
    rcases hv2_all yh hyh.1 with rfl | rfl | rfl
    · have := hyh.2.1; omega
    · exact hyh
    · have := hyh.2.1; omega
  obtain ⟨r₁, hr1_211, huv1_in, hyv1_adj, hyv1_t1, hyv1_end, hv1_notT1⟩ :=
    heavyDart_exit hM (by have := hv₁.1.1; omega) hv1_notVB hv1_heavy
  obtain ⟨r₂, hr2_211, huv2_in, hyv2_adj, hyv2_t1, hyv2_end, hv2_notT2⟩ :=
    heavyDart_exit hM (by have := hv₂.1.1; omega) hv2_notVB hv2_heavy
  let T₁ := compB G hM r₁
  let T₂ := compB G hM r₂
  let uv1 := otherEnd G v₁ v1_1
  let yv1 := otherPrev G v₁ v1_1
  let uv2 := otherEnd G v₂ v2_1
  let yv2 := otherPrev G v₂ v2_1
  have hw_notT1 : w ∉ T₁ := fun h => hw_notVB (compB_subset_VB G hM r₁ h)
  have hv2_notT1 : v₂ ∉ T₁ := fun h => hv2_notVB (compB_subset_VB G hM r₁ h)
  have hw_notT2 : w ∉ T₂ := fun h => hw_notVB (compB_subset_VB G hM r₂ h)
  have hv1_notT2 : v₁ ∉ T₂ := fun h => hv1_notVB (compB_subset_VB G hM r₂ h)
  obtain ⟨_, _, y2r1, _, _, hy2r1, _, _, hy2r1_t, _, _, _, _⟩ := extract_211_darts hM hr1_211
  obtain ⟨_, _, y2r2, _, _, hy2r2, _, _, hy2r2_t, _, _, _, _⟩ := extract_211_darts hM hr2_211
  have hr1T1 : r₁ ∈ T₁ := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr1_211))
  have hr2T2 : r₂ ∈ T₂ := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr2_211))
  have hw_ner1 : w ≠ r₁ := fun h => hw_notT1 (by rw [h]; exact hr1T1)
  have hv1_ner1 : v₁ ≠ r₁ := fun h => hv1_notT1 (by rw [h]; exact hr1T1)
  have hv2_ner1 : v₂ ≠ r₁ := fun h => hv2_notT1 (by rw [h]; exact hr1T1)
  have hw_ner2 : w ≠ r₂ := fun h => hw_notT2 (by rw [h]; exact hr2T2)
  have hv1_ner2 : v₁ ≠ r₂ := fun h => hv1_notT2 (by rw [h]; exact hr2T2)
  have hv2_ner2 : v₂ ≠ r₂ := fun h => hv2_notT2 (by rw [h]; exact hr2T2)
  have hy2r1_notT1 : otherEnd G r₁ y2r1 ∉ T₁ := otherEnd_t2_not_mem_compB hM hr1_211 hy2r1 hy2r1_t
  have hy2r2_notT2 : otherEnd G r₂ y2r2 ∉ T₂ := otherEnd_t2_not_mem_compB hM hr2_211 hy2r2 hy2r2_t
  by_cases hTeq : T₁ = T₂
  · -- Case H3c-same: T₁ = T₂! Unique root r₁ = r₂!
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      have hr2_in : r₂ ∈ T₁ := hTeq ▸ hr2T2
      exact graphB_at_most_one_211 hM hr1_211 hr2_211 hne ((mem_compB hM).mp hr2_in).2
    subst hr_eq
    have huv2_in1 : uv2 ∈ T₁ := hTeq ▸ huv2_in
    let X : Finset V := insert w (insert v₁ (insert v₂ T₁))
    have hX : X ⊆ V3 G := by
      intro x hx; simp only [X, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | rfl | hxT
      · exact (mem_V3 G).mpr (by have := hw.1; omega)
      · exact (mem_V3 G).mpr (by have := hv₁.1.1; omega)
      · exact (mem_V3 G).mpr (by have := hv₂.1.1; omega)
      · exact VB_subset_V3 G (compB_subset_VB G hM r₁ hxT)
    obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨w, by simp [X]⟩
    let ef := extF hM hX f
    have hne_dart : (uv1, yv1) ≠ (uv2, yv2) := fun heq => by
      have h1 : uv1 = uv2 := congrArg Prod.fst heq; have h2 : yv1 = yv2 := congrArg Prod.snd heq
      exact hne12 (hyv1_end.symm.trans ((by rw [h1, h2] : otherEnd G uv1 yv1 = otherEnd G uv2 yv2).trans hyv2_end))
    -- Glue helper for T₁ = T₂!
    have hglue_same : ∀ (cw cv1 cv2 : Fin 5) (cT : V → Fin 5),
        (cycleGraph 5).Adj cw cv1 → (cycleGraph 5).Adj cw cv2 →
        ¬ (cycleGraph 5).Adj (cT uv1) cv1 → ¬ (cycleGraph 5).Adj (cT uv2) cv2 →
        (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∈ T₁ → ¬ (cycleGraph 5).Adj (cT u) (cT (otherEnd G u y))) →
        (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₁ →
          (u, y) ≠ (uv1, yv1) → (u, y) ≠ (uv2, yv2) → ¬ (cycleGraph 5).Adj (cT u) (ef u y)) →
        (otherEnd G w w2 ∉ X → cw ≠ ef w w2) → (otherEnd G w w2 = r₁ → cw ≠ cT r₁) →
        (otherEnd G v₁ v1_2 ∉ X → cv1 ≠ ef v₁ v1_2) → (otherEnd G v₁ v1_2 = v₂ → cv1 ≠ cv2) → (otherEnd G v₁ v1_2 = r₁ → cv1 ≠ cT r₁) →
        (otherEnd G v₂ v2_2 ∉ X → cv2 ≠ ef v₂ v2_2) → (otherEnd G v₂ v2_2 = v₁ → cv2 ≠ cv1) → (otherEnd G v₂ v2_2 = r₁ → cv2 ≠ cT r₁) →
        (otherEnd G r₁ y2r1 ∉ X → cT r₁ ≠ ef r₁ y2r1) → (otherEnd G r₁ y2r1 = w → cT r₁ ≠ cw) →
        (otherEnd G r₁ y2r1 = v₁ → cT r₁ ≠ cv1) → (otherEnd G r₁ y2r1 = v₂ → cT r₁ ≠ cv2) →
        False := by
      intro cw cv1 cv2 cT ha1 ha2 hc1 hc2 hTint hText'
        hw_ext hw_r hv1_ext hv1_2e hv1_r hv2_ext hv2_1e hv2_r hr_ext hr_w hr_1 hr_2
      let cX : V → Fin 5 := fun x => if x = w then cw else if x = v₁ then cv1 else if x = v₂ then cv2 else cT x
      have hT_cX : ∀ u ∈ T₁, cX u = cT u := fun u hu => by
        have huw : u ≠ w := fun h => hw_notT1 (h ▸ hu)
        have hu1 : u ≠ v₁ := fun h => hv1_notT1 (h ▸ hu)
        have hu2 : u ≠ v₂ := fun h => hv2_notT1 (h ▸ hu)
        simp only [cX, huw, hu1, hu2, ↓reduceIte]
      have hne_w1 : cw ≠ cv1 := (cycleGraph 5).ne_of_adj ha1
      have hne_w2 : cw ≠ cv2 := (cycleGraph 5).ne_of_adj ha2
      refine hM.no_extend_on_X hX f cX ?_ ?_
      · intro u hu y huy hend
        simp only [X, Finset.mem_insert] at hu
        rcases hu with hu | hu | hu | huT
        · subst u
          rcases hw_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, ↓reduceIte, hwt2, threadCompat]
            simp only [X, Finset.mem_insert] at hend
            rcases hend with h | h | h | hT
            · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
            · simp only [h, hnew1.symm, ↓reduceIte]; exact hne_w1
            · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact hne_w2
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr1_211 (by have := hw.1; omega) huy hwt2 hT
              rw [her, show (if r₁ = w then cw else if r₁ = v₁ then cv1 else if r₁ = v₂ then cv2 else cT r₁) = cT r₁ from hT_cX r₁ hr1T1]
              exact hw_r her
          · rw [htw1, otherEnd_of_tLen_zero G htw1]; simp only [cX, ↓reduceIte, hnew1.symm, threadCompat]; exact ha1
          · rw [htw2, otherEnd_of_tLen_zero G htw2]; simp only [cX, ↓reduceIte, hnew2.symm, hne12.symm, threadCompat]; exact ha2
        · subst u
          rcases hv1_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, hnew1.symm, ↓reduceIte, hv1_2t, threadCompat]
            simp only [X, Finset.mem_insert] at hend
            rcases hend with h | h | h | hT
            · simp only [h, ↓reduceIte]; exact hne_w1.symm
            · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
            · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact hv1_2e h
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr1_211 (by have := hv₁.1.1; omega) huy hv1_2t hT
              rw [her, show (if r₁ = w then cw else if r₁ = v₁ then cv1 else if r₁ = v₂ then cv2 else cT r₁) = cT r₁ from hT_cX r₁ hr1T1]
              exact hv1_r her
          · simp only [cX, hnew1.symm, ↓reduceIte, hv1_1t, threadCompat]
            rw [show (if otherEnd G v₁ v1_1 = w then cw else if otherEnd G v₁ v1_1 = v₁ then cv1 else if otherEnd G v₁ v1_1 = v₂ then cv2 else cT (otherEnd G v₁ v1_1)) =
              cT uv1 from hT_cX uv1 huv1_in]
            exact fun h => hc1 h.symm
          · rw [hv10_eq, ht1w, otherEnd_of_tLen_zero G ht1w]; simp only [cX, hnew1.symm, ↓reduceIte, threadCompat]; exact ha1.symm
        · subst u
          rcases hv2_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2_2t, threadCompat]
            simp only [X, Finset.mem_insert] at hend
            rcases hend with h | h | h | hT
            · simp only [h, ↓reduceIte]; exact hne_w2.symm
            · simp only [h, hnew1.symm, ↓reduceIte]; exact hv2_1e h
            · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr1_211 (by have := hv₂.1.1; omega) huy hv2_2t hT
              rw [her, show (if r₁ = w then cw else if r₁ = v₁ then cv1 else if r₁ = v₂ then cv2 else cT r₁) = cT r₁ from hT_cX r₁ hr1T1]
              exact hv2_r her
          · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2_1t, threadCompat]
            rw [show (if otherEnd G v₂ v2_1 = w then cw else if otherEnd G v₂ v2_1 = v₁ then cv1 else if otherEnd G v₂ v2_1 = v₂ then cv2 else cT (otherEnd G v₂ v2_1)) =
              cT uv2 from hT_cX uv2 huv2_in1]
            exact fun h => hc2 h.symm
          · rw [hv20_eq, ht2w, otherEnd_of_tLen_zero G ht2w]; simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, threadCompat]; exact ha2.symm
        · rw [hT_cX u huT]
          rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t huT huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            simp only [X, Finset.mem_insert] at hend
            rcases hend with hw_e | hv1_e | hv2_e | hT_e
            · exact absurd hw_e (otherEnd_t1_ne_of_cnt0 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ huT))) huy ht1 (cnt1_eq_zero_of_is200 hM hw))
            · simp only [cX, hv1_e, hnew1.symm, ↓reduceIte]
              have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ huT))) huy ht1 hv1_e hv₁.1.2.2.1 hv1_1 hv1_1t
              rw [show u = uv1 from congrArg Prod.fst ho]; exact hc1
            · simp only [cX, hv2_e, hnew2.symm, hne12.symm, ↓reduceIte]
              have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ huT))) huy ht1 hv2_e hv₂.1.2.2.1 hv2_1 hv2_1t
              rw [show u = uv2 from congrArg Prod.fst ho]; exact hc2
            · rw [hT_cX _ hT_e]; exact hTint u huT y huy ht1 hT_e
          · subst u; subst y
            simp only [hy2r1_t, threadCompat]
            simp only [X, Finset.mem_insert] at hend
            rcases hend with hw_e | hv1_e | hv2_e | hT_e
            · simp only [cX, hw_e, ↓reduceIte]; exact hr_w hw_e
            · simp only [cX, hv1_e, hnew1.symm, ↓reduceIte]; exact hr_1 hv1_e
            · simp only [cX, hv2_e, hnew2.symm, hne12.symm, ↓reduceIte]; exact hr_2 hv2_e
            · exact absurd hT_e hy2r1_notT1
      · intro u hu y huy hout
        rw [← extF_eq hM hX f hu huy hout]
        simp only [X, Finset.mem_insert] at hu
        rcases hu with hu | hu | hu | huT
        · subst u
          simp only [cX, ↓reduceIte]
          rcases hw_all y huy with hy | hy | hy <;> subst y
          · simp only [hwt2, threadCompat]; exact hw_ext hout
          · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw1]; simp [X]
          · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw2]; simp [X]
        · subst u
          simp only [cX, hnew1.symm, ↓reduceIte]
          rcases hv1_all y huy with hy | hy | hy <;> subst y
          · simp only [hv1_2t, threadCompat]; exact hv1_ext hout
          · exfalso; apply hout; simp [X, T₁, huv1_in]
          · exfalso; apply hout; rw [hv10_eq, otherEnd_of_tLen_zero G ht1w]; simp [X]
        · subst u
          simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte]
          rcases hv2_all y huy with hy | hy | hy <;> subst y
          · simp only [hv2_2t, threadCompat]; exact hv2_ext hout
          · exfalso; apply hout; simp [X, T₁, huv2_in]
          · exfalso; apply hout; rw [hv20_eq, otherEnd_of_tLen_zero G ht2w]; simp [X]
        · rw [hT_cX u huT]
          rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t huT huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            have houtT : otherEnd G u y ∉ T₁ := fun h => hout (by simp [X, h])
            refine hText' u huT y huy ht1 houtT ?_ ?_
            · intro heq; apply hout
              have h1 : u = uv1 := congrArg Prod.fst heq; have h2 : y = yv1 := congrArg Prod.snd heq
              subst u; subst y; rw [hyv1_end]; simp [X]
            · intro heq; apply hout
              have h1 : u = uv2 := congrArg Prod.fst heq; have h2 : y = yv2 := congrArg Prod.snd heq
              subst u; subst y; rw [hyv2_end]; simp [X]
          · subst u; subst y
            simp only [hy2r1_t, threadCompat]; exact hr_ext hout
    -- Helper: once we have a fixed `cr` avoiding `ef r₁ y2r1` AND `A` (|A| ≥ 3) with StrongPaths M1, M2:
    have hsolve_fixed_cr : ∀ (cr : Fin 5) (A : Finset (Fin 5)) (M1 M2 : Fin 5 → Finset (Fin 5)),
        3 ≤ A.card → StrongPath M1 → StrongPath M2 →
        (otherEnd G r₁ y2r1 ∉ X → cr ≠ ef r₁ y2r1) →
        (∀ x ∈ A, ∀ cv1 ∈ M1 x, ∀ cv2 ∈ M2 x, ∃ cT : V → Fin 5, cT r₁ = cr ∧
          ¬ (cycleGraph 5).Adj (cT uv1) cv1 ∧ ¬ (cycleGraph 5).Adj (cT uv2) cv2 ∧
          (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∈ T₁ → ¬ (cycleGraph 5).Adj (cT u) (cT (otherEnd G u y))) ∧
          (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₁ →
            (u, y) ≠ (uv1, yv1) → (u, y) ≠ (uv2, yv2) → ¬ (cycleGraph 5).Adj (cT u) (ef u y))) →
        False := by
      intro cr A M1 M2 hA3 hM1 hM2 hcr_ext hbuild
      let fw_f := if otherEnd G r₁ y2r1 = w then cr else ef w w2
      let f1_f := if otherEnd G r₁ y2r1 = v₁ then cr else ef v₁ v1_2
      let f2_f := if otherEnd G r₁ y2r1 = v₂ then cr else ef v₂ v2_2
      have hsym_w : otherEnd G w w2 = r₁ ↔ otherEnd G r₁ y2r1 = w :=
        ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2d hwt2 h hr1_211.2.1 hy2r1 hy2r1_t).2,
         fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hw.2.1 hw2d hwt2).2⟩
      have hsym_1 : otherEnd G v₁ v1_2 = r₁ ↔ otherEnd G r₁ y2r1 = v₁ :=
        ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1.1; omega) hv1_2 hv1_2t h hr1_211.2.1 hy2r1 hy2r1_t).2,
         fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv₁.1.2.1 hv1_2 hv1_2t).2⟩
      have hsym_2 : otherEnd G v₂ v2_2 = r₁ ↔ otherEnd G r₁ y2r1 = v₂ :=
        ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hr1_211.2.1 hy2r1 hy2r1_t).2,
         fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv₂.1.2.1 hv2_2 hv2_2t).2⟩
      have hsym_12 : otherEnd G v₁ v1_2 = v₂ ↔ otherEnd G v₂ v2_2 = v₁ :=
        ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1.1; omega) hv1_2 hv1_2t h hv₂.1.2.1 hv2_2 hv2_2t).2,
         fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hv₁.1.2.1 hv1_2 hv1_2t).2⟩
      by_cases h12 : otherEnd G v₁ v1_2 = v₂
      · obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨cw, hcw_ne, cv1, hcv1, cv2, hcv2, hne_c, ha1, ha2⟩ :=
          strongRow_distinct_adj_targets_ge_two (hM1.1 x) (hM2.1 x) fw_f
        obtain ⟨cT, hcr, hc1, hc2, hTint, hText'⟩ := hbuild x hxA cv1 hcv1 cv2 hcv2
        refine hglue_same cw cv1 cv2 cT ha1 ha2 hc1 hc2 hTint hText' ?_ ?_
          (fun hout => absurd (by rw [h12]; simp [X]) hout) (fun _ => hne_c)
          (fun h => absurd (h12.symm.trans h) hv2_ner1)
          (fun hout => absurd (by rw [hsym_12.mp h12]; simp [X]) hout) (fun _ => hne_c.symm)
          (fun h => absurd ((hsym_12.mp h12).symm.trans h) hv1_ner1)
          (fun hout => hcr ▸ hcr_ext hout)
          (fun h => hcr ▸ (by simpa [fw_f, h] using hcw_ne : cw ≠ cr).symm)
          (fun h => absurd (h12.symm.trans (hsym_1.mpr h)) hv2_ner1)
          (fun h => absurd ((hsym_12.mp h12).symm.trans (hsym_2.mpr h)) hv1_ner1)
        · intro hout; have hne : otherEnd G r₁ y2r1 ≠ w := fun h => hout (by rw [hsym_w.mpr h]; simp [X, hr1T1])
          simpa [fw_f, hne] using hcw_ne
        · intro h; rw [hcr]; simpa [fw_f, hsym_w.mp h] using hcw_ne
      · obtain ⟨x, hxA, h4⟩ := strongPath_exists_adjImage_erase_ge_four hM1 f1_f hA3
        have h3 : 3 ≤ (adjImage ((M2 x).erase f2_f)).card :=
          card_adj_image_ge_three (by have := strongPath_card_ge_three hM2 x; have := card_erase_ge (A := M2 x) f2_f; omega)
        have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase fw_f).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        obtain ⟨cw, hcwE, hcw1, hcw2⟩ := fin5_three_inter_nonempty hAw4 h4 h3
        obtain ⟨cv1, hcv1E, ha1⟩ := mem_adjImage.mp hcw1
        obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
        have hcw_ne := (Finset.mem_erase.mp hcwE).1
        obtain ⟨hcv1_ne, hcv1M⟩ := Finset.mem_erase.mp hcv1E
        obtain ⟨hcv2_ne, hcv2M⟩ := Finset.mem_erase.mp hcv2E
        obtain ⟨cT, hcr, hc1, hc2, hTint, hText'⟩ := hbuild x hxA cv1 hcv1M cv2 hcv2M
        refine hglue_same cw cv1 cv2 cT ha1.symm ha2.symm hc1 hc2 hTint hText' ?_ ?_ ?_ (fun h => absurd h h12) ?_
          ?_ (fun h => absurd (hsym_12.mpr h) h12) ?_ (fun hout => hcr ▸ hcr_ext hout) ?_ ?_ ?_
        · intro hout; have hne : otherEnd G r₁ y2r1 ≠ w := fun h => hout (by rw [hsym_w.mpr h]; simp [X, hr1T1])
          simpa [fw_f, hne] using hcw_ne
        · intro h; rw [hcr]; simpa [fw_f, hsym_w.mp h] using hcw_ne
        · intro hout; have hne : otherEnd G r₁ y2r1 ≠ v₁ := fun h => hout (by rw [hsym_1.mpr h]; simp [X, hr1T1])
          simpa [f1_f, hne] using hcv1_ne
        · intro h; rw [hcr]; simpa [f1_f, hsym_1.mp h] using hcv1_ne
        · intro hout; have hne : otherEnd G r₁ y2r1 ≠ v₂ := fun h => hout (by rw [hsym_2.mpr h]; simp [X, hr1T1])
          simpa [f2_f, hne] using hcv2_ne
        · intro h; rw [hcr]; simpa [f2_f, hsym_2.mp h] using hcv2_ne
        · intro h; rw [hcr]; exact (by simpa [fw_f, h] using hcw_ne : cw ≠ cr).symm
        · intro h; rw [hcr]; exact (by simpa [f1_f, h] using hcv1_ne : cv1 ≠ cr).symm
        · intro h; rw [hcr]; exact (by simpa [f2_f, h] using hcv2_ne : cv2 ≠ cr).symm
    rcases activeTree_two_exits hM hr1_211 uv1 yv1 uv2 yv2 huv1_in hyv1_adj hyv1_t1 (hyv1_end.symm ▸ hv1_notT1)
        huv2_in1 hyv2_adj hyv2_t1 (hyv2_end.symm ▸ hv2_notT1) hne_dart ef with
      ⟨M1, M2, hM1, hM2, hText⟩ | ⟨x_r, M0, M1, M2, hM0, hM1, hM2, hText⟩
    · -- Split at r₁!
      by_cases h12 : otherEnd G v₁ v1_2 = v₂
      · obtain ⟨cr, hcrE⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ (ef r₁ y2r1)), Finset.card_univ, Fintype.card_fin]; omega :
          0 < ((Finset.univ : Finset (Fin 5)).erase (ef r₁ y2r1)).card)
        let fw_f := if otherEnd G r₁ y2r1 = w then cr else ef w w2
        obtain ⟨cw, hcw_ne, cv1, hcv1, cv2, hcv2, hne_c, ha1, ha2⟩ :=
          strongRow_distinct_adj_targets_ge_two (hM1.1 cr) (hM2.1 cr) fw_f
        obtain ⟨cT, hcr, hc1, hc2, hTint, hText'⟩ := hText cr cv1 cv2 hcv1 hcv2
        have hsym_w : otherEnd G w w2 = r₁ ↔ otherEnd G r₁ y2r1 = w :=
          ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2d hwt2 h hr1_211.2.1 hy2r1 hy2r1_t).2,
           fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hw.2.1 hw2d hwt2).2⟩
        have hsym_1 : otherEnd G v₁ v1_2 = r₁ ↔ otherEnd G r₁ y2r1 = v₁ :=
          ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1.1; omega) hv1_2 hv1_2t h hr1_211.2.1 hy2r1 hy2r1_t).2,
           fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv₁.1.2.1 hv1_2 hv1_2t).2⟩
        have hsym_2 : otherEnd G v₂ v2_2 = r₁ ↔ otherEnd G r₁ y2r1 = v₂ :=
          ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hr1_211.2.1 hy2r1 hy2r1_t).2,
           fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv₂.1.2.1 hv2_2 hv2_2t).2⟩
        have hsym_12 : otherEnd G v₂ v2_2 = v₁ :=
          (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1.1; omega) hv1_2 hv1_2t h12 hv₂.1.2.1 hv2_2 hv2_2t).2
        refine hglue_same cw cv1 cv2 cT ha1 ha2 hc1 hc2 hTint hText' ?_ ?_
          (fun hout => absurd (by rw [h12]; simp [X]) hout) (fun _ => hne_c)
          (fun h => absurd (h12.symm.trans h) hv2_ner1)
          (fun hout => absurd (by rw [hsym_12]; simp [X]) hout) (fun _ => hne_c.symm)
          (fun h => absurd (hsym_12.symm.trans h) hv1_ner1)
          (fun _ => hcr ▸ (Finset.mem_erase.mp hcrE).1)
          (fun h => hcr ▸ (by simpa [fw_f, h] using hcw_ne : cw ≠ cr).symm)
          (fun h => absurd (h12.symm.trans (hsym_1.mpr h)) hv2_ner1)
          (fun h => absurd (hsym_12.symm.trans (hsym_2.mpr h)) hv1_ner1)
        · intro hout; have hne : otherEnd G r₁ y2r1 ≠ w := fun h => hout (by rw [hsym_w.mpr h]; simp [X, hr1T1])
          simpa [fw_f, hne] using hcw_ne
        · intro h; rw [hcr]; simpa [fw_f, hsym_w.mp h] using hcw_ne
      · -- ¬ (v₁ -(2)- v₂): split on r₁'s 2-thread target (v₁, v₂, w, ext)!
        have hsym_w : otherEnd G w w2 = r₁ ↔ otherEnd G r₁ y2r1 = w :=
          ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2d hwt2 h hr1_211.2.1 hy2r1 hy2r1_t).2,
           fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hw.2.1 hw2d hwt2).2⟩
        have hsym_1 : otherEnd G v₁ v1_2 = r₁ ↔ otherEnd G r₁ y2r1 = v₁ :=
          ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1.1; omega) hv1_2 hv1_2t h hr1_211.2.1 hy2r1 hy2r1_t).2,
           fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv₁.1.2.1 hv1_2 hv1_2t).2⟩
        have hsym_2 : otherEnd G v₂ v2_2 = r₁ ↔ otherEnd G r₁ y2r1 = v₂ :=
          ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hr1_211.2.1 hy2r1 hy2r1_t).2,
           fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv₂.1.2.1 hv2_2 hv2_2t).2⟩
        have hsym_12 : otherEnd G v₂ v2_2 ≠ v₁ := fun h => h12 (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hv₁.1.2.1 hv1_2 hv1_2t).2
        by_cases hr1_v1 : otherEnd G r₁ y2r1 = v₁
        · -- Use M2 on Finset.univ with f = ef v₂ v2_2!
          obtain ⟨cr, _, h4⟩ := strongPath_exists_adjImage_erase_ge_four hM2 (ef v₂ v2_2) (by decide : 3 ≤ (Finset.univ : Finset (Fin 5)).card)
          have h3 : 3 ≤ (adjImage ((M1 cr).erase cr)).card :=
            card_adj_image_ge_three (by have := strongPath_card_ge_three hM1 cr; have := card_erase_ge (A := M1 cr) cr; omega)
          have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          obtain ⟨cw, hcwE, hcw2, hcw1⟩ := fin5_three_inter_nonempty hAw4 h4 h3
          obtain ⟨cv1, hcv1E, ha1⟩ := mem_adjImage.mp hcw1
          obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
          obtain ⟨hcv1_ne, hcv1M⟩ := Finset.mem_erase.mp hcv1E
          obtain ⟨hcv2_ne, hcv2M⟩ := Finset.mem_erase.mp hcv2E
          obtain ⟨cT, hcr, hc1, hc2, hTint, hText'⟩ := hText cr cv1 cv2 hcv1M hcv2M
          exact hglue_same cw cv1 cv2 cT ha1.symm ha2.symm hc1 hc2 hTint hText'
            (fun _ => (Finset.mem_erase.mp hcwE).1)
            (fun h => absurd ((hsym_w.mp h).symm.trans hr1_v1) hnew1)
            (fun hout => absurd (by rw [hsym_1.mpr hr1_v1]; simp [X, hr1T1]) hout) (fun h => absurd h h12) (fun _ => hcr ▸ hcv1_ne)
            (fun _ => hcv2_ne) (fun h => absurd h hsym_12)
            (fun h => absurd ((hsym_2.mp h).symm.trans hr1_v1) hne12.symm)
            (fun hout => absurd (by rw [hr1_v1]; simp [X]) hout)
            (fun h => absurd (hr1_v1.symm.trans h) hnew1.symm) (fun _ => hcr ▸ hcv1_ne.symm)
            (fun h => absurd (hr1_v1.symm.trans h) hne12)
        · -- Not r₁ -(2)- v₁! Use M1 on (Finset.univ.erase (ef r₁ y2r1)) with f = ef v₁ v1_2!
          have hAr : 3 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef r₁ y2r1)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨cr, hcrE, h4⟩ := strongPath_exists_adjImage_erase_ge_four hM1 (ef v₁ v1_2) hAr
          let fw_f := if otherEnd G r₁ y2r1 = w then cr else ef w w2
          let f2_f := if otherEnd G r₁ y2r1 = v₂ then cr else ef v₂ v2_2
          have h3 : 3 ≤ (adjImage ((M2 cr).erase f2_f)).card :=
            card_adj_image_ge_three (by have := strongPath_card_ge_three hM2 cr; have := card_erase_ge (A := M2 cr) f2_f; omega)
          have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase fw_f).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          obtain ⟨cw, hcwE, hcw1, hcw2⟩ := fin5_three_inter_nonempty hAw4 h4 h3
          obtain ⟨cv1, hcv1E, ha1⟩ := mem_adjImage.mp hcw1
          obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
          have hcw_ne := (Finset.mem_erase.mp hcwE).1
          obtain ⟨hcv1_ne, hcv1M⟩ := Finset.mem_erase.mp hcv1E
          obtain ⟨hcv2_ne, hcv2M⟩ := Finset.mem_erase.mp hcv2E
          obtain ⟨cT, hcr, hc1, hc2, hTint, hText'⟩ := hText cr cv1 cv2 hcv1M hcv2M
          refine hglue_same cw cv1 cv2 cT ha1.symm ha2.symm hc1 hc2 hTint hText' ?_ ?_
            (fun _ => hcv1_ne) (fun h => absurd h h12) (fun h => absurd (hsym_1.mp h) hr1_v1)
            ?_ (fun h => absurd h hsym_12) ?_
            (fun _ => hcr ▸ (Finset.mem_erase.mp hcrE).1) ?_ (fun h => absurd h hr1_v1) ?_
          · intro hout; have hne : otherEnd G r₁ y2r1 ≠ w := fun h => hout (by rw [hsym_w.mpr h]; simp [X, hr1T1])
            simpa [fw_f, hne] using hcw_ne
          · intro h; rw [hcr]; simpa [fw_f, hsym_w.mp h] using hcw_ne
          · intro hout; have hne : otherEnd G r₁ y2r1 ≠ v₂ := fun h => hout (by rw [hsym_2.mpr h]; simp [X, hr1T1])
            simpa [f2_f, hne] using hcv2_ne
          · intro h; rw [hcr]; simpa [f2_f, hsym_2.mp h] using hcv2_ne
          · intro h; rw [hcr]; exact (by simpa [fw_f, h] using hcw_ne : cw ≠ cr).symm
          · intro h; rw [hcr]; exact (by simpa [f2_f, h] using hcv2_ne : cv2 ≠ cr).symm
    · -- Split below r₁! Pick ANY cr ∈ (nonAdjSet x_r).erase (ef r₁ y2r1) and apply hsolve_fixed_cr!
      have hLr_pos : 0 < ((nonAdjSet x_r).erase (ef r₁ y2r1)).card := by
        have h1 := card_nonAdjSet x_r; have h2 := card_erase_ge (A := nonAdjSet x_r) (ef r₁ y2r1); omega
      obtain ⟨cr, hcrE⟩ := Finset.card_pos.mp hLr_pos
      obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
      exact hsolve_fixed_cr cr (M0 cr) M1 M2 (strongPath_card_ge_three hM0 cr) hM1 hM2 (fun _ => hcr_ne)
        (fun x hx cv1 h1 cv2 h2 => hText cr hcr_na x hx cv1 h1 cv2 h2)
  · -- Case H3c-disjoint: T₁ ≠ T₂ (hence Disjoint T₁ T₂)!
    have hdisj : Disjoint T₁ T₂ := compB_disjoint_of_ne hM hTeq
    have hr12_ne : r₁ ≠ r₂ := fun h => hTeq (by simp [T₁, T₂, h])
    let X : Finset V := insert w (insert v₁ (insert v₂ (T₁ ∪ T₂)))
    have hX : X ⊆ V3 G := by
      intro x hx; simp only [X, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | rfl | rfl | hx1 | hx2
      · exact (mem_V3 G).mpr (by have := hw.1; omega)
      · exact (mem_V3 G).mpr (by have := hv₁.1.1; omega)
      · exact (mem_V3 G).mpr (by have := hv₂.1.1; omega)
      · exact VB_subset_V3 G (compB_subset_VB G hM r₁ hx1)
      · exact VB_subset_V3 G (compB_subset_VB G hM r₂ hx2)
    obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨w, by simp [X]⟩
    let ef := extF hM hX f
    obtain ⟨x₁, M₁, hM₁, hT1ext⟩ :=
      activeTree_one_exit hM hr1_211 uv1 yv1 huv1_in hyv1_adj hyv1_t1 (hyv1_end.symm ▸ hv1_notT1) ef
    obtain ⟨x₂, M₂, hM₂, hT2ext⟩ :=
      activeTree_one_exit hM hr2_211 uv2 yv2 huv2_in hyv2_adj hyv2_t1 (hyv2_end.symm ▸ hv2_notT2) ef
    -- All 2-thread symmetry equivalences among {w, v₁, v₂, r₁, r₂} (each has cntLen 2 = 1)!
    have hsym_wr1 : otherEnd G w w2 = r₁ ↔ otherEnd G r₁ y2r1 = w :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2d hwt2 h hr1_211.2.1 hy2r1 hy2r1_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hw.2.1 hw2d hwt2).2⟩
    have hsym_wr2 : otherEnd G w w2 = r₂ ↔ otherEnd G r₂ y2r2 = w :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hw.1; omega) hw2d hwt2 h hr2_211.2.1 hy2r2 hy2r2_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr2_211.1; omega) hy2r2 hy2r2_t h hw.2.1 hw2d hwt2).2⟩
    have hsym_v1v2 : otherEnd G v₁ v1_2 = v₂ ↔ otherEnd G v₂ v2_2 = v₁ :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1.1; omega) hv1_2 hv1_2t h hv₂.1.2.1 hv2_2 hv2_2t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hv₁.1.2.1 hv1_2 hv1_2t).2⟩
    have hsym_v1r1 : otherEnd G v₁ v1_2 = r₁ ↔ otherEnd G r₁ y2r1 = v₁ :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1.1; omega) hv1_2 hv1_2t h hr1_211.2.1 hy2r1 hy2r1_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv₁.1.2.1 hv1_2 hv1_2t).2⟩
    have hsym_v1r2 : otherEnd G v₁ v1_2 = r₂ ↔ otherEnd G r₂ y2r2 = v₁ :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₁.1.1; omega) hv1_2 hv1_2t h hr2_211.2.1 hy2r2 hy2r2_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr2_211.1; omega) hy2r2 hy2r2_t h hv₁.1.2.1 hv1_2 hv1_2t).2⟩
    have hsym_v2r1 : otherEnd G v₂ v2_2 = r₁ ↔ otherEnd G r₁ y2r1 = v₂ :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hr1_211.2.1 hy2r1 hy2r1_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv₂.1.2.1 hv2_2 hv2_2t).2⟩
    have hsym_v2r2 : otherEnd G v₂ v2_2 = r₂ ↔ otherEnd G r₂ y2r2 = v₂ :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv₂.1.1; omega) hv2_2 hv2_2t h hr2_211.2.1 hy2r2 hy2r2_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr2_211.1; omega) hy2r2 hy2r2_t h hv₂.1.2.1 hv2_2 hv2_2t).2⟩
    have hsym_r1r2 : otherEnd G r₁ y2r1 = r₂ ↔ otherEnd G r₂ y2r2 = r₁ :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hr2_211.2.1 hy2r2 hy2r2_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr2_211.1; omega) hy2r2 hy2r2_t h hr1_211.2.1 hy2r1 hy2r1_t).2⟩
    -- Glue helper for T₁ ≠ T₂!
    have hglue_disj : ∀ (cr1 cr2 cw cv1 cv2 : Fin 5),
        cr1 ∈ nonAdjSet x₁ → cv1 ∈ M₁ cr1 → cr2 ∈ nonAdjSet x₂ → cv2 ∈ M₂ cr2 →
        (cycleGraph 5).Adj cw cv1 → (cycleGraph 5).Adj cw cv2 →
        (otherEnd G w w2 ∉ X → cw ≠ ef w w2) → (otherEnd G w w2 = r₁ → cw ≠ cr1) → (otherEnd G w w2 = r₂ → cw ≠ cr2) →
        (otherEnd G v₁ v1_2 ∉ X → cv1 ≠ ef v₁ v1_2) → (otherEnd G v₁ v1_2 = v₂ → cv1 ≠ cv2) →
        (otherEnd G v₁ v1_2 = r₁ → cv1 ≠ cr1) → (otherEnd G v₁ v1_2 = r₂ → cv1 ≠ cr2) →
        (otherEnd G v₂ v2_2 ∉ X → cv2 ≠ ef v₂ v2_2) → (otherEnd G v₂ v2_2 = r₁ → cv2 ≠ cr1) → (otherEnd G v₂ v2_2 = r₂ → cv2 ≠ cr2) →
        (otherEnd G r₁ y2r1 ∉ X → cr1 ≠ ef r₁ y2r1) → (otherEnd G r₁ y2r1 = r₂ → cr1 ≠ cr2) →
        (otherEnd G r₂ y2r2 ∉ X → cr2 ≠ ef r₂ y2r2) → False := by
      intro cr1 cr2 cw cv1 cv2 hcr1 hcv1M hcr2 hcv2M ha1 ha2
        hw_ext hw_r1 hw_r2 hv1_ext hv1_v2 hv1_r1 hv1_r2 hv2_ext hv2_r1 hv2_r2 hr1_ext hr1_r2 hr2_ext
      obtain ⟨cT1, hcr1_eq, hc1, hT1int, hT1ext'⟩ := hT1ext cr1 hcr1 cv1 hcv1M
      obtain ⟨cT2, hcr2_eq, hc2, hT2int, hT2ext'⟩ := hT2ext cr2 hcr2 cv2 hcv2M
      let cX : V → Fin 5 := fun x =>
        if x = w then cw else if x = v₁ then cv1 else if x = v₂ then cv2 else if x ∈ T₁ then cT1 x else cT2 x
      have hT1_cX : ∀ u ∈ T₁, cX u = cT1 u := fun u hu => by
        have huw : u ≠ w := fun h => hw_notT1 (h ▸ hu)
        have hu1 : u ≠ v₁ := fun h => hv1_notT1 (h ▸ hu)
        have hu2 : u ≠ v₂ := fun h => hv2_notT1 (h ▸ hu)
        simp only [cX, huw, hu1, hu2, hu, ↓reduceIte]
      have hT2_cX : ∀ u ∈ T₂, cX u = cT2 u := fun u hu => by
        have huw : u ≠ w := fun h => hw_notT2 (h ▸ hu)
        have hu1 : u ≠ v₁ := fun h => hv1_notT2 (h ▸ hu)
        have hu2 : u ≠ v₂ := fun h => hv2_notT2 (h ▸ hu)
        have hun1 : u ∉ T₁ := Finset.disjoint_right.mp hdisj hu
        simp only [cX, huw, hu1, hu2, hun1, ↓reduceIte]
      have hne_w1 : cw ≠ cv1 := (cycleGraph 5).ne_of_adj ha1
      have hne_w2 : cw ≠ cv2 := (cycleGraph 5).ne_of_adj ha2
      -- Helper: a 1-thread leaving T₁ cannot enter T₂ (else T₁ = T₂)!
      have ht1_not_T2 : ∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₂ := fun u hu y huy ht1 h2 => by
        have hadjB : (graphB G hM).Adj u (otherEnd G u y) :=
          (graphB_adj_iff hM).mpr ⟨compB_subset_VB G hM r₁ hu, compB_subset_VB G hM r₂ h2, y, huy, ht1, rfl⟩
        have hmem1 : otherEnd G u y ∈ T₁ := (mem_compB hM).mpr
          ⟨compB_subset_VB G hM r₂ h2, ((mem_compB hM).mp hu).2.trans hadjB.reachable⟩
        exact Finset.disjoint_left.mp hdisj hmem1 h2
      have ht2_not_T1 : ∀ u ∈ T₂, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₁ := fun u hu y huy ht1 h1 => by
        have hadjB : (graphB G hM).Adj u (otherEnd G u y) :=
          (graphB_adj_iff hM).mpr ⟨compB_subset_VB G hM r₂ hu, compB_subset_VB G hM r₁ h1, y, huy, ht1, rfl⟩
        have hmem2 : otherEnd G u y ∈ T₂ := (mem_compB hM).mpr
          ⟨compB_subset_VB G hM r₁ h1, ((mem_compB hM).mp hu).2.trans hadjB.reachable⟩
        exact Finset.disjoint_left.mp hdisj h1 hmem2
      refine hM.no_extend_on_X hX f cX ?_ ?_
      · intro u hu y huy hend
        simp only [X, Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with hu | hu | hu | hu1 | hu2
        · subst u
          rcases hw_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, ↓reduceIte, hwt2, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with h | h | h | hT1 | hT2
            · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
            · simp only [h, hnew1.symm, ↓reduceIte]; exact hne_w1
            · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact hne_w2
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr1_211 (by have := hw.1; omega) huy hwt2 hT1
              rw [her, show (if r₁ = w then cw else if r₁ = v₁ then cv1 else if r₁ = v₂ then cv2 else if r₁ ∈ T₁ then cT1 r₁ else cT2 r₁) = cT1 r₁ from hT1_cX r₁ hr1T1, hcr1_eq]
              exact hw_r1 her
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr2_211 (by have := hw.1; omega) huy hwt2 hT2
              rw [her, show (if r₂ = w then cw else if r₂ = v₁ then cv1 else if r₂ = v₂ then cv2 else if r₂ ∈ T₁ then cT1 r₂ else cT2 r₂) = cT2 r₂ from hT2_cX r₂ hr2T2, hcr2_eq]
              exact hw_r2 her
          · rw [htw1, otherEnd_of_tLen_zero G htw1]; simp only [cX, ↓reduceIte, hnew1.symm, threadCompat]; exact ha1
          · rw [htw2, otherEnd_of_tLen_zero G htw2]; simp only [cX, ↓reduceIte, hnew2.symm, hne12.symm, threadCompat]; exact ha2
        · subst u
          rcases hv1_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, hnew1.symm, ↓reduceIte, hv1_2t, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with h | h | h | hT1 | hT2
            · simp only [h, ↓reduceIte]; exact hne_w1.symm
            · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
            · simp only [h, hnew2.symm, hne12.symm, ↓reduceIte]; exact hv1_v2 h
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr1_211 (by have := hv₁.1.1; omega) huy hv1_2t hT1
              rw [her, show (if r₁ = w then cw else if r₁ = v₁ then cv1 else if r₁ = v₂ then cv2 else if r₁ ∈ T₁ then cT1 r₁ else cT2 r₁) = cT1 r₁ from hT1_cX r₁ hr1T1, hcr1_eq]
              exact hv1_r1 her
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr2_211 (by have := hv₁.1.1; omega) huy hv1_2t hT2
              rw [her, show (if r₂ = w then cw else if r₂ = v₁ then cv1 else if r₂ = v₂ then cv2 else if r₂ ∈ T₁ then cT1 r₂ else cT2 r₂) = cT2 r₂ from hT2_cX r₂ hr2T2, hcr2_eq]
              exact hv1_r2 her
          · simp only [cX, hnew1.symm, ↓reduceIte, hv1_1t, threadCompat]
            rw [show (if otherEnd G v₁ v1_1 = w then cw else if otherEnd G v₁ v1_1 = v₁ then cv1 else if otherEnd G v₁ v1_1 = v₂ then cv2 else if otherEnd G v₁ v1_1 ∈ T₁ then cT1 (otherEnd G v₁ v1_1) else cT2 (otherEnd G v₁ v1_1)) =
              cT1 uv1 from hT1_cX uv1 huv1_in]
            exact fun h => hc1 h.symm
          · rw [hv10_eq, ht1w, otherEnd_of_tLen_zero G ht1w]; simp only [cX, hnew1.symm, ↓reduceIte, threadCompat]; exact ha1.symm
        · subst u
          rcases hv2_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2_2t, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with h | h | h | hT1 | hT2
            · simp only [h, ↓reduceIte]; exact hne_w2.symm
            · simp only [h, hnew1.symm, ↓reduceIte]; exact (hv1_v2 (hsym_v1v2.mpr h)).symm
            · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr1_211 (by have := hv₂.1.1; omega) huy hv2_2t hT1
              rw [her, show (if r₁ = w then cw else if r₁ = v₁ then cv1 else if r₁ = v₂ then cv2 else if r₁ ∈ T₁ then cT1 r₁ else cT2 r₁) = cT1 r₁ from hT1_cX r₁ hr1T1, hcr1_eq]
              exact hv2_r1 her
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr2_211 (by have := hv₂.1.1; omega) huy hv2_2t hT2
              rw [her, show (if r₂ = w then cw else if r₂ = v₁ then cv1 else if r₂ = v₂ then cv2 else if r₂ ∈ T₁ then cT1 r₂ else cT2 r₂) = cT2 r₂ from hT2_cX r₂ hr2T2, hcr2_eq]
              exact hv2_r2 her
          · simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, hv2_1t, threadCompat]
            rw [show (if otherEnd G v₂ v2_1 = w then cw else if otherEnd G v₂ v2_1 = v₁ then cv1 else if otherEnd G v₂ v2_1 = v₂ then cv2 else if otherEnd G v₂ v2_1 ∈ T₁ then cT1 (otherEnd G v₂ v2_1) else cT2 (otherEnd G v₂ v2_1)) =
              cT2 uv2 from hT2_cX uv2 huv2_in]
            exact fun h => hc2 h.symm
          · rw [hv20_eq, ht2w, otherEnd_of_tLen_zero G ht2w]; simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte, threadCompat]; exact ha2.symm
        · rw [hT1_cX u hu1]
          rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t hu1 huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with hw_e | hv1_e | hv2_e | hT1_e | hT2_e
            · exact absurd hw_e (otherEnd_t1_ne_of_cnt0 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ hu1))) huy ht1 (cnt1_eq_zero_of_is200 hM hw))
            · simp only [cX, hv1_e, hnew1.symm, ↓reduceIte]
              have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ hu1))) huy ht1 hv1_e hv₁.1.2.2.1 hv1_1 hv1_1t
              rw [show u = uv1 from congrArg Prod.fst ho]; exact hc1
            · exfalso
              have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ hu1))) huy ht1 hv2_e hv₂.1.2.2.1 hv2_1 hv2_1t
              have hu_eq : u = uv2 := congrArg Prod.fst ho
              exact Finset.disjoint_left.mp hdisj hu1 (hu_eq ▸ huv2_in)
            · rw [hT1_cX _ hT1_e]; exact hT1int u hu1 y huy ht1 hT1_e
            · exact absurd hT2_e (ht1_not_T2 u hu1 y huy ht1)
          · subst u; subst y
            simp only [hy2r1_t, threadCompat, hcr1_eq]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with hw_e | hv1_e | hv2_e | hT1_e | hT2_e
            · simp only [cX, hw_e, ↓reduceIte]; exact (hw_r1 (hsym_wr1.mpr hw_e)).symm
            · simp only [cX, hv1_e, hnew1.symm, ↓reduceIte]; exact (hv1_r1 (hsym_v1r1.mpr hv1_e)).symm
            · simp only [cX, hv2_e, hnew2.symm, hne12.symm, ↓reduceIte]; exact (hv2_r1 (hsym_v2r1.mpr hv2_e)).symm
            · exact absurd hT1_e hy2r1_notT1
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr2_211 (by have := hr1_211.1; omega) hy2r1 hy2r1_t hT2_e
              rw [her, hT2_cX r₂ hr2T2, hcr2_eq]; exact hr1_r2 her
        · rw [hT2_cX u hu2]
          rcases compB_dart_tLen hM hr2_211 hy2r2 hy2r2_t hu2 huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with hw_e | hv1_e | hv2_e | hT1_e | hT2_e
            · exact absurd hw_e (otherEnd_t1_ne_of_cnt0 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₂ hu2))) huy ht1 (cnt1_eq_zero_of_is200 hM hw))
            · exfalso
              have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₂ hu2))) huy ht1 hv1_e hv₁.1.2.2.1 hv1_1 hv1_1t
              have hu_eq : u = uv1 := congrArg Prod.fst ho
              exact Finset.disjoint_right.mp hdisj hu2 (hu_eq ▸ huv1_in)
            · simp only [cX, hv2_e, hnew2.symm, hne12.symm, ↓reduceIte]
              have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₂ hu2))) huy ht1 hv2_e hv₂.1.2.2.1 hv2_1 hv2_1t
              rw [show u = uv2 from congrArg Prod.fst ho]; exact hc2
            · exact absurd hT1_e (ht2_not_T1 u hu2 y huy ht1)
            · rw [hT2_cX _ hT2_e]; exact hT2int u hu2 y huy ht1 hT2_e
          · subst u; subst y
            simp only [hy2r2_t, threadCompat, hcr2_eq]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with hw_e | hv1_e | hv2_e | hT1_e | hT2_e
            · simp only [cX, hw_e, ↓reduceIte]; exact (hw_r2 (hsym_wr2.mpr hw_e)).symm
            · simp only [cX, hv1_e, hnew1.symm, ↓reduceIte]; exact (hv1_r2 (hsym_v1r2.mpr hv1_e)).symm
            · simp only [cX, hv2_e, hnew2.symm, hne12.symm, ↓reduceIte]; exact (hv2_r2 (hsym_v2r2.mpr hv2_e)).symm
            · have her := otherEnd_t2_eq_root_of_mem_compB hM hr1_211 (by have := hr2_211.1; omega) hy2r2 hy2r2_t hT1_e
              rw [her, hT1_cX r₁ hr1T1, hcr1_eq]; exact (hr1_r2 (hsym_r1r2.mpr her)).symm
            · exact absurd hT2_e hy2r2_notT2
      · intro u hu y huy hout
        rw [← extF_eq hM hX f hu huy hout]
        simp only [X, Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with hu | hu | hu | hu1 | hu2
        · subst u
          simp only [cX, ↓reduceIte]
          rcases hw_all y huy with hy | hy | hy <;> subst y
          · simp only [hwt2, threadCompat]; exact hw_ext hout
          · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw1]; simp [X]
          · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htw2]; simp [X]
        · subst u
          simp only [cX, hnew1.symm, ↓reduceIte]
          rcases hv1_all y huy with hy | hy | hy <;> subst y
          · simp only [hv1_2t, threadCompat]; exact hv1_ext hout
          · exfalso; apply hout; simp [X, T₁, huv1_in]
          · exfalso; apply hout; rw [hv10_eq, otherEnd_of_tLen_zero G ht1w]; simp [X]
        · subst u
          simp only [cX, hnew2.symm, hne12.symm, ↓reduceIte]
          rcases hv2_all y huy with hy | hy | hy <;> subst y
          · simp only [hv2_2t, threadCompat]; exact hv2_ext hout
          · exfalso; apply hout; simp [X, T₂, huv2_in]
          · exfalso; apply hout; rw [hv20_eq, otherEnd_of_tLen_zero G ht2w]; simp [X]
        · rw [hT1_cX u hu1]
          rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t hu1 huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            have houtT : otherEnd G u y ∉ T₁ := fun h => hout (by simp [X, h])
            refine hT1ext' u hu1 y huy ht1 houtT fun heq => hout ?_
            have h1 : u = uv1 := congrArg Prod.fst heq; have h2 : y = yv1 := congrArg Prod.snd heq
            subst u; subst y; rw [hyv1_end]; simp [X]
          · subst u; subst y
            simp only [hy2r1_t, threadCompat, hcr1_eq]; exact hr1_ext hout
        · rw [hT2_cX u hu2]
          rcases compB_dart_tLen hM hr2_211 hy2r2 hy2r2_t hu2 huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            have houtT : otherEnd G u y ∉ T₂ := fun h => hout (by simp [X, h])
            refine hT2ext' u hu2 y huy ht1 houtT fun heq => hout ?_
            have h1 : u = uv2 := congrArg Prod.fst heq; have h2 : y = yv2 := congrArg Prod.snd heq
            subst u; subst y; rw [hyv2_end]; simp [X]
          · subst u; subst y
            simp only [hy2r2_t, threadCompat, hcr2_eq]; exact hr2_ext hout
    -- Now solve ALL 2-thread matchings among {w, v₁, v₂, r₁, r₂} cleanly in 4 cases!
    by_cases hv1v2 : otherEnd G v₁ v1_2 = v₂
    · -- Case 1: v₁ -(2)- v₂! (So neither v₁ nor v₂ is 2-linked to r₁ or r₂!)
      have hv2v1 : otherEnd G v₂ v2_2 = v₁ := hsym_v1v2.mp hv1v2
      by_cases hwr1 : otherEnd G w w2 = r₁
      · -- w -(2)- r₁, r₂ ext! |M₂(L_r2)| ≥ 4 -> adjSet cw ⊆ M₂(L_r2) for some cw!
        have hLr2 : 2 ≤ ((nonAdjSet x₂).erase (ef r₂ y2r2)).card := by
          have h1 := card_nonAdjSet x₂; have h2 := card_erase_ge (A := nonAdjSet x₂) (ef r₂ y2r2); omega
        obtain ⟨A, hA3, hAsub⟩ := exists_adjSet_subset_of_card_ge_four (strongPath_union_ge_four hM₂ hLr2)
        obtain ⟨cw, hcwA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have hLr1 : 2 ≤ ((nonAdjSet x₁).erase cw).card := by
          have h1 := card_nonAdjSet x₁; have h2 := card_erase_ge (A := nonAdjSet x₁) cw; omega
        obtain ⟨cv1, hcv1U, cv2, hcv2U, hne_c, ha1, ha2⟩ :=
          adjSet_hit_and_distinct (strongPath_union_ge_four hM₁ hLr1) (hAsub cw hcwA)
        obtain ⟨cr1, hcr1E, hcv1M⟩ := Finset.mem_biUnion.mp hcv1U
        obtain ⟨cr2, hcr2E, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
        obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
        obtain ⟨hcr2_ne, hcr2_na⟩ := Finset.mem_erase.mp hcr2E
        exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1 ha2
          (fun hout => absurd (by rw [hwr1]; simp [X, hr1T1]) hout) (fun _ => hcr1_ne.symm)
          (fun h => absurd (hwr1.symm.trans h) hr12_ne)
          (fun hout => absurd (by rw [hv1v2]; simp [X]) hout) (fun _ => hne_c)
          (fun h => absurd (hv1v2.symm.trans h) hv2_ner1) (fun h => absurd (hv1v2.symm.trans h) hv2_ner2)
          (fun hout => absurd (by rw [hv2v1]; simp [X]) hout)
          (fun h => absurd (hv2v1.symm.trans h) hv1_ner1) (fun h => absurd (hv2v1.symm.trans h) hv1_ner2)
          (fun hout => absurd (by rw [hsym_wr1.mp hwr1]; simp [X]) hout)
          (fun h => absurd ((hsym_wr1.mp hwr1).symm.trans h) hw_ner2) (fun _ => hcr2_ne)
      · by_cases hwr2 : otherEnd G w w2 = r₂
        · -- Symmetric: w -(2)- r₂, r₁ ext!
          have hLr1 : 2 ≤ ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
            have h1 := card_nonAdjSet x₁; have h2 := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
          obtain ⟨A, hA3, hAsub⟩ := exists_adjSet_subset_of_card_ge_four (strongPath_union_ge_four hM₁ hLr1)
          obtain ⟨cw, hcwA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          have hLr2 : 2 ≤ ((nonAdjSet x₂).erase cw).card := by
            have h1 := card_nonAdjSet x₂; have h2 := card_erase_ge (A := nonAdjSet x₂) cw; omega
          obtain ⟨cv2, hcv2U, cv1, hcv1U, hne_c, ha2, ha1⟩ :=
            adjSet_hit_and_distinct (strongPath_union_ge_four hM₂ hLr2) (hAsub cw hcwA)
          obtain ⟨cr1, hcr1E, hcv1M⟩ := Finset.mem_biUnion.mp hcv1U
          obtain ⟨cr2, hcr2E, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
          obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
          obtain ⟨hcr2_ne, hcr2_na⟩ := Finset.mem_erase.mp hcr2E
          exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1 ha2
            (fun hout => absurd (by rw [hwr2]; simp [X, hr2T2]) hout) (fun h => absurd h hwr1) (fun _ => hcr2_ne.symm)
            (fun hout => absurd (by rw [hv1v2]; simp [X]) hout) (fun _ => hne_c.symm)
            (fun h => absurd (hv1v2.symm.trans h) hv2_ner1) (fun h => absurd (hv1v2.symm.trans h) hv2_ner2)
            (fun hout => absurd (by rw [hv2v1]; simp [X]) hout)
            (fun h => absurd (hv2v1.symm.trans h) hv1_ner1) (fun h => absurd (hv2v1.symm.trans h) hv1_ner2)
            (fun _ => hcr1_ne) (fun h => absurd ((hsym_r1r2.mp h).symm.trans (hsym_wr2.mp hwr2)) hw_ner1.symm)
            (fun hout => absurd (by rw [hsym_wr2.mp hwr2]; simp [X]) hout)
        · -- Neither w-(2)-r₁ nor w-(2)-r₂! Pick cr1 ∈ (nonAdjSet x₁).erase (ef r₁ y2r1), then |M₁ cr1| ≥ 3,
          -- and L_r2 = (nonAdjSet x₂).erase (if r₁-(2)-r₂ then cr1 else ef r₂ y2r2) -> |M₂(L_r2)| ≥ 4!
          have hLr1_pos : 0 < ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
            have h1 := card_nonAdjSet x₁; have h2 := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
          obtain ⟨cr1, hcr1E⟩ := Finset.card_pos.mp hLr1_pos
          obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
          let fr2 := if otherEnd G r₁ y2r1 = r₂ then cr1 else ef r₂ y2r2
          have hLr2 : 2 ≤ ((nonAdjSet x₂).erase fr2).card := by
            have h1 := card_nonAdjSet x₂; have h2 := card_erase_ge (A := nonAdjSet x₂) fr2; omega
          have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          obtain ⟨cw, hcwE, cv2, hcv2U, cv1, hcv1M, hne_c, ha2, ha1⟩ :=
            exists_distinct_adj_targets (by omega : 3 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card)
              (strongPath_union_ge_four hM₂ hLr2) (strongPath_card_ge_three hM₁ cr1)
          obtain ⟨cr2, hcr2E, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
          obtain ⟨hcr2_ne, hcr2_na⟩ := Finset.mem_erase.mp hcr2E
          refine hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1 ha2
            (fun _ => (Finset.mem_erase.mp hcwE).1) (fun h => absurd h hwr1) (fun h => absurd h hwr2)
            (fun hout => absurd (by rw [hv1v2]; simp [X]) hout) (fun _ => hne_c.symm)
            (fun h => absurd (hv1v2.symm.trans h) hv2_ner1) (fun h => absurd (hv1v2.symm.trans h) hv2_ner2)
            (fun hout => absurd (by rw [hv2v1]; simp [X]) hout)
            (fun h => absurd (hv2v1.symm.trans h) hv1_ner1) (fun h => absurd (hv2v1.symm.trans h) hv1_ner2)
            (fun _ => hcr1_ne) (fun h => (by simpa [fr2, h] using hcr2_ne : cr2 ≠ cr1).symm) ?_
          intro hout
          have hne : otherEnd G r₁ y2r1 ≠ r₂ := fun h => hout (by rw [hsym_r1r2.mp h]; simp [X, hr1T1])
          simpa [fr2, hne] using hcr2_ne
    · -- Case 2: ¬ (v₁ -(2)- v₂)! Check cross edges: r₁-(2)-r₂, r₁-(2)-v₂, v₁-(2)-r₂, or NO cross edge!
      by_cases hr1r2 : otherEnd G r₁ y2r1 = r₂
      · -- Cross edge r₁ -(2)- r₂! Pick cr1 ∈ nonAdjSet x₁ with |adjImage ((M₁ cr1).erase (ef v₁ v1_2))| ≥ 4!
        obtain ⟨cr1, hcr1_na, h4⟩ :=
          strongPath_exists_adjImage_erase_ge_four hM₁ (ef v₁ v1_2) (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₁).card)
        have hLr2 : 2 ≤ ((nonAdjSet x₂).erase cr1).card := by
          have h1 := card_nonAdjSet x₂; have h2 := card_erase_ge (A := nonAdjSet x₂) cr1; omega
        let S2 := (((nonAdjSet x₂).erase cr1).biUnion M₂).erase (ef v₂ v2_2)
        have hS2_3 : 3 ≤ S2.card := by
          dsimp only [S2]; have h1 := strongPath_union_ge_four hM₂ hLr2
          have h2 := card_erase_ge (A := ((nonAdjSet x₂).erase cr1).biUnion M₂) (ef v₂ v2_2); omega
        have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        obtain ⟨cw, hcwE, hcw1, hcw2⟩ := fin5_three_inter_nonempty hAw4 h4 (by have := card_adj_image_ge_four hS2_3; omega : 3 ≤ (adjImage S2).card)
        obtain ⟨cv1, hcv1E, ha1⟩ := mem_adjImage.mp hcw1
        obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
        obtain ⟨hcv1_ne, hcv1M⟩ := Finset.mem_erase.mp hcv1E
        obtain ⟨hcv2_ne, hcv2U⟩ := Finset.mem_erase.mp hcv2E
        obtain ⟨cr2, hcr2E, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
        obtain ⟨hcr2_ne, hcr2_na⟩ := Finset.mem_erase.mp hcr2E
        exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1.symm ha2.symm
          (fun _ => (Finset.mem_erase.mp hcwE).1)
          (fun h => absurd ((hsym_wr1.mp h).symm.trans hr1r2) hw_ner2)
          (fun h => absurd ((hsym_wr2.mp h).symm.trans (hsym_r1r2.mp hr1r2)) hw_ner1)
          (fun _ => hcv1_ne) (fun h => absurd h hv1v2)
          (fun h => absurd ((hsym_v1r1.mp h).symm.trans hr1r2) hv1_ner2)
          (fun h => absurd ((hsym_v1r2.mp h).symm.trans (hsym_r1r2.mp hr1r2)) hv1_ner1)
          (fun _ => hcv2_ne)
          (fun h => absurd ((hsym_v2r1.mp h).symm.trans hr1r2) hv2_ner2)
          (fun h => absurd ((hsym_v2r2.mp h).symm.trans (hsym_r1r2.mp hr1r2)) hv2_ner1)
          (fun hout => absurd (by rw [hr1r2]; simp [X, hr2T2]) hout) (fun _ => hcr2_ne.symm)
          (fun hout => absurd (by rw [hsym_r1r2.mp hr1r2]; simp [X, hr1T1]) hout)
      · by_cases hr1v2 : otherEnd G r₁ y2r1 = v₂
        · -- Cross edge r₁ -(2)- v₂! Check if v₁ -(2)- r₂ or w -(2)- r₂ or neither!
          by_cases hv1r2 : otherEnd G v₁ v1_2 = r₂
          · -- BOTH r₁ -(2)- v₂ AND v₁ -(2)- r₂!
            obtain ⟨cr1, hcr1_na⟩ := Finset.card_pos.mp (by rw [card_nonAdjSet]; omega : 0 < (nonAdjSet x₁).card)
            obtain ⟨cr2, hcr2_na, h4⟩ :=
              strongPath_exists_adjImage_erase_ge_four hM₂ cr1 (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₂).card)
            have h3 : 3 ≤ (adjImage ((M₁ cr1).erase cr2)).card :=
              card_adj_image_ge_three (by have := strongPath_card_ge_three hM₁ cr1; have := card_erase_ge (A := M₁ cr1) cr2; omega)
            have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            obtain ⟨cw, hcwE, hcw2, hcw1⟩ := fin5_three_inter_nonempty hAw4 h4 h3
            obtain ⟨cv1, hcv1E, ha1⟩ := mem_adjImage.mp hcw1
            obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
            obtain ⟨hcv1_ne, hcv1M⟩ := Finset.mem_erase.mp hcv1E
            obtain ⟨hcv2_ne, hcv2M⟩ := Finset.mem_erase.mp hcv2E
            exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1.symm ha2.symm
              (fun _ => (Finset.mem_erase.mp hcwE).1)
              (fun h => absurd ((hsym_wr1.mp h).symm.trans hr1v2) hnew2)
              (fun h => absurd ((hsym_wr2.mp h).symm.trans (hsym_v1r2.mp hv1r2)) hnew1)
              (fun hout => absurd (by rw [hv1r2]; simp [X, hr2T2]) hout) (fun h => absurd h hv1v2)
              (fun h => absurd ((hsym_v1r1.mp h).symm.trans hr1v2) hne12) (fun _ => hcv1_ne)
              (fun hout => absurd (by rw [hsym_v2r1.mpr hr1v2]; simp [X, hr1T1]) hout) (fun _ => hcv2_ne)
              (fun h => absurd ((hsym_v2r2.mp h).symm.trans (hsym_v1r2.mp hv1r2)) hne12.symm)
              (fun hout => absurd (by rw [hr1v2]; simp [X]) hout) (fun h => absurd h hr1r2)
              (fun hout => absurd (by rw [hsym_v1r2.mp hv1r2]; simp [X]) hout)
          · -- r₁ -(2)- v₂ and ¬ (v₁ -(2)- r₂)! Pick cr1 ∈ nonAdjSet x₁ with |adjImage ((M₁ cr1).erase (ef v₁ v1_2))| ≥ 4!
            obtain ⟨cr1, hcr1_na, h4⟩ :=
              strongPath_exists_adjImage_erase_ge_four hM₁ (ef v₁ v1_2) (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₁).card)
            by_cases hwr2 : otherEnd G w w2 = r₂
            · -- Also w -(2)- r₂! Pick cw ∈ adjImage ((M₁ cr1).erase (ef v₁ v1_2)) ∩ nonAdjSet cr1!
              obtain ⟨cw, hcw1, hcw_na⟩ := fin5_inter_nonempty
                (by rw [card_nonAdjSet]; omega : 6 ≤ (adjImage ((M₁ cr1).erase (ef v₁ v1_2))).card + (nonAdjSet cr1).card)
              obtain ⟨cv1, hcv1E, ha1⟩ := mem_adjImage.mp hcw1
              obtain ⟨hcv1_ne, hcv1M⟩ := Finset.mem_erase.mp hcv1E
              have hLr2 : 2 ≤ ((nonAdjSet x₂).erase cw).card := by
                have h1 := card_nonAdjSet x₂; have h2 := card_erase_ge (A := nonAdjSet x₂) cw; omega
              obtain ⟨cv2, hcv2_adj, hcv2U⟩ := fin5_inter_nonempty
                (by rw [card_adjSet]; have := strongPath_union_ge_four hM₂ hLr2; omega :
                  6 ≤ (adjSet cw).card + (((nonAdjSet x₂).erase cw).biUnion M₂).card)
              obtain ⟨cr2, hcr2E, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
              obtain ⟨hcr2_ne, hcr2_na⟩ := Finset.mem_erase.mp hcr2E
              have hcv2_ne : cv2 ≠ cr1 := fun h => (mem_nonAdjSet.mp hcw_na) (h ▸ (mem_adjSet.mp hcv2_adj).symm)
              exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1.symm (mem_adjSet.mp hcv2_adj)
                (fun hout => absurd (by rw [hwr2]; simp [X, hr2T2]) hout)
                (fun h => absurd ((hsym_wr1.mp h).symm.trans hr1v2) hnew2) (fun _ => hcr2_ne.symm)
                (fun _ => hcv1_ne) (fun h => absurd h hv1v2)
                (fun h => absurd ((hsym_v1r1.mp h).symm.trans hr1v2) hne12) (fun h => absurd h hv1r2)
                (fun hout => absurd (by rw [hsym_v2r1.mpr hr1v2]; simp [X, hr1T1]) hout) (fun _ => hcv2_ne)
                (fun h => absurd ((hsym_v2r2.mp h).symm.trans (hsym_wr2.mp hwr2)) hnew2.symm)
                (fun hout => absurd (by rw [hr1v2]; simp [X]) hout) (fun h => absurd h hr1r2)
                (fun hout => absurd (by rw [hsym_wr2.mp hwr2]; simp [X]) hout)
            · -- r₂ ext! U2 = M₂((nonAdjSet x₂).erase (ef r₂ y2r2)) has size ≥ 4, erase cr1 -> ≥ 3 -> adjImage ≥ 4!
              have hLr2 : 2 ≤ ((nonAdjSet x₂).erase (ef r₂ y2r2)).card := by
                have h1 := card_nonAdjSet x₂; have h2 := card_erase_ge (A := nonAdjSet x₂) (ef r₂ y2r2); omega
              let S2 := (((nonAdjSet x₂).erase (ef r₂ y2r2)).biUnion M₂).erase cr1
              have hS2_3 : 3 ≤ S2.card := by
                dsimp only [S2]; have h1 := strongPath_union_ge_four hM₂ hLr2
                have h2 := card_erase_ge (A := ((nonAdjSet x₂).erase (ef r₂ y2r2)).biUnion M₂) cr1; omega
              have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              obtain ⟨cw, hcwE, hcw1, hcw2⟩ := fin5_three_inter_nonempty hAw4 h4 (by have := card_adj_image_ge_four hS2_3; omega : 3 ≤ (adjImage S2).card)
              obtain ⟨cv1, hcv1E, ha1⟩ := mem_adjImage.mp hcw1
              obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
              obtain ⟨hcv1_ne, hcv1M⟩ := Finset.mem_erase.mp hcv1E
              obtain ⟨hcv2_ne, hcv2U⟩ := Finset.mem_erase.mp hcv2E
              obtain ⟨cr2, hcr2E, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
              obtain ⟨hcr2_ne, hcr2_na⟩ := Finset.mem_erase.mp hcr2E
              exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1.symm ha2.symm
                (fun _ => (Finset.mem_erase.mp hcwE).1)
                (fun h => absurd ((hsym_wr1.mp h).symm.trans hr1v2) hnew2) (fun h => absurd h hwr2)
                (fun _ => hcv1_ne) (fun h => absurd h hv1v2)
                (fun h => absurd ((hsym_v1r1.mp h).symm.trans hr1v2) hne12) (fun h => absurd h hv1r2)
                (fun hout => absurd (by rw [hsym_v2r1.mpr hr1v2]; simp [X, hr1T1]) hout) (fun _ => hcv2_ne)
                (fun h => absurd ((hsym_v2r1.mpr hr1v2).symm.trans h) hr12_ne)
                (fun hout => absurd (by rw [hr1v2]; simp [X]) hout) (fun h => absurd h hr1r2) (fun _ => hcr2_ne)
        · by_cases hv1r2 : otherEnd G v₁ v1_2 = r₂
          · -- Symmetric cross edge v₁ -(2)- r₂ (with ¬ (r₁ -(2)- v₂))!
            obtain ⟨cr2, hcr2_na, h4⟩ :=
              strongPath_exists_adjImage_erase_ge_four hM₂ (ef v₂ v2_2) (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₂).card)
            by_cases hwr1 : otherEnd G w w2 = r₁
            · obtain ⟨cw, hcw2, hcw_na⟩ := fin5_inter_nonempty
                (by rw [card_nonAdjSet]; omega : 6 ≤ (adjImage ((M₂ cr2).erase (ef v₂ v2_2))).card + (nonAdjSet cr2).card)
              obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
              obtain ⟨hcv2_ne, hcv2M⟩ := Finset.mem_erase.mp hcv2E
              have hLr1 : 2 ≤ ((nonAdjSet x₁).erase cw).card := by
                have h1 := card_nonAdjSet x₁; have h2 := card_erase_ge (A := nonAdjSet x₁) cw; omega
              obtain ⟨cv1, hcv1_adj, hcv1U⟩ := fin5_inter_nonempty
                (by rw [card_adjSet]; have := strongPath_union_ge_four hM₁ hLr1; omega :
                  6 ≤ (adjSet cw).card + (((nonAdjSet x₁).erase cw).biUnion M₁).card)
              obtain ⟨cr1, hcr1E, hcv1M⟩ := Finset.mem_biUnion.mp hcv1U
              obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
              have hcv1_ne : cv1 ≠ cr2 := fun h => (mem_nonAdjSet.mp hcw_na) (h ▸ (mem_adjSet.mp hcv1_adj).symm)
              exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M (mem_adjSet.mp hcv1_adj) ha2.symm
                (fun hout => absurd (by rw [hwr1]; simp [X, hr1T1]) hout) (fun _ => hcr1_ne.symm)
                (fun h => absurd ((hsym_wr2.mp h).symm.trans (hsym_v1r2.mp hv1r2)) hnew1)
                (fun hout => absurd (by rw [hv1r2]; simp [X, hr2T2]) hout) (fun h => absurd h hv1v2)
                (fun h => absurd (hv1r2.symm.trans h) hr12_ne.symm) (fun _ => hcv1_ne)
                (fun _ => hcv2_ne) (fun h => absurd (hsym_v2r1.mp h) hr1v2)
                (fun h => absurd ((hsym_v2r2.mp h).symm.trans (hsym_v1r2.mp hv1r2)) hne12.symm)
                (fun hout => absurd (by rw [hsym_wr1.mp hwr1]; simp [X]) hout) (fun h => absurd h hr1r2)
                (fun hout => absurd (by rw [hsym_v1r2.mp hv1r2]; simp [X]) hout)
            · have hLr1 : 2 ≤ ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
                have h1 := card_nonAdjSet x₁; have h2 := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
              let S1 := (((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M₁).erase cr2
              have hS1_3 : 3 ≤ S1.card := by
                dsimp only [S1]; have h1 := strongPath_union_ge_four hM₁ hLr1
                have h2 := card_erase_ge (A := ((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M₁) cr2; omega
              have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              obtain ⟨cw, hcwE, hcw2, hcw1⟩ := fin5_three_inter_nonempty hAw4 h4 (by have := card_adj_image_ge_four hS1_3; omega : 3 ≤ (adjImage S1).card)
              obtain ⟨cv1, hcv1E, ha1⟩ := mem_adjImage.mp hcw1
              obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw2
              obtain ⟨hcv1_ne, hcv1U⟩ := Finset.mem_erase.mp hcv1E
              obtain ⟨hcv2_ne, hcv2M⟩ := Finset.mem_erase.mp hcv2E
              obtain ⟨cr1, hcr1E, hcv1M⟩ := Finset.mem_biUnion.mp hcv1U
              obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
              exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1.symm ha2.symm
                (fun _ => (Finset.mem_erase.mp hcwE).1) (fun h => absurd h hwr1)
                (fun h => absurd ((hsym_wr2.mp h).symm.trans (hsym_v1r2.mp hv1r2)) hnew1)
                (fun hout => absurd (by rw [hv1r2]; simp [X, hr2T2]) hout) (fun h => absurd h hv1v2)
                (fun h => absurd (hv1r2.symm.trans h) hr12_ne.symm) (fun _ => hcv1_ne)
                (fun _ => hcv2_ne) (fun h => absurd (hsym_v2r1.mp h) hr1v2)
                (fun h => absurd ((hsym_v2r2.mp h).symm.trans (hsym_v1r2.mp hv1r2)) hne12.symm)
                (fun _ => hcr1_ne) (fun h => absurd h hr1r2)
                (fun hout => absurd (by rw [hsym_v1r2.mp hv1r2]; simp [X]) hout)
          · -- NO CROSS EDGE between {r₁, v₁} and {r₂, v₂}! Completely independent sides!
            -- For side i (i ∈ {1, 2}) when ¬ (w -(2)- r_i), build a set C_i of size ≥ 4 of good cw!
            have hside1 : otherEnd G w w2 ≠ r₁ → ∃ C₁ : Finset (Fin 5), 4 ≤ C₁.card ∧
                ∀ cw ∈ C₁, ∃ cr1 ∈ nonAdjSet x₁, ∃ cv1 ∈ M₁ cr1, (cycleGraph 5).Adj cw cv1 ∧
                  (otherEnd G v₁ v1_2 ∉ X → cv1 ≠ ef v₁ v1_2) ∧ (otherEnd G v₁ v1_2 = r₁ → cv1 ≠ cr1) ∧
                  (otherEnd G r₁ y2r1 ∉ X → cr1 ≠ ef r₁ y2r1) := fun hnw1 => by
              by_cases h1 : otherEnd G v₁ v1_2 = r₁
              · have hS4 := strongPath_self_avoid_ge_four hM₁ (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₁).card)
                refine ⟨adjImage (Finset.univ.filter (fun cv : Fin 5 => ∃ cr ∈ nonAdjSet x₁, cr ≠ cv ∧ cv ∈ M₁ cr)),
                  by rw [adj_image_eq_univ_of_card_ge_four hS4, Finset.card_univ, Fintype.card_fin]; omega, fun cw hcw => ?_⟩
                obtain ⟨cv1, hcv1S, ha1⟩ := mem_adjImage.mp hcw
                obtain ⟨_, cr1, hcr1_na, hne_c, hcv1M⟩ := Finset.mem_filter.mp hcv1S
                exact ⟨cr1, hcr1_na, cv1, hcv1M, ha1.symm, fun hout => absurd (by rw [h1]; simp [X, hr1T1]) hout,
                  fun _ => hne_c.symm, fun hout => absurd (by rw [hsym_v1r1.mp h1]; simp [X]) hout⟩
              · have hLr1 : 2 ≤ ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
                  have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
                let S1 := (((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M₁).erase (ef v₁ v1_2)
                have hS1_3 : 3 ≤ S1.card := by
                  dsimp only [S1]; have ha := strongPath_union_ge_four hM₁ hLr1
                  have hb := card_erase_ge (A := ((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M₁) (ef v₁ v1_2); omega
                refine ⟨adjImage S1, card_adj_image_ge_four hS1_3, fun cw hcw => ?_⟩
                obtain ⟨cv1, hcv1E, ha1⟩ := mem_adjImage.mp hcw
                obtain ⟨hcv1_ne, hcv1U⟩ := Finset.mem_erase.mp hcv1E
                obtain ⟨cr1, hcr1E, hcv1M⟩ := Finset.mem_biUnion.mp hcv1U
                obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
                exact ⟨cr1, hcr1_na, cv1, hcv1M, ha1.symm, fun _ => hcv1_ne, fun h => absurd h h1, fun _ => hcr1_ne⟩
            have hside2 : otherEnd G w w2 ≠ r₂ → ∃ C₂ : Finset (Fin 5), 4 ≤ C₂.card ∧
                ∀ cw ∈ C₂, ∃ cr2 ∈ nonAdjSet x₂, ∃ cv2 ∈ M₂ cr2, (cycleGraph 5).Adj cw cv2 ∧
                  (otherEnd G v₂ v2_2 ∉ X → cv2 ≠ ef v₂ v2_2) ∧ (otherEnd G v₂ v2_2 = r₂ → cv2 ≠ cr2) ∧
                  (otherEnd G r₂ y2r2 ∉ X → cr2 ≠ ef r₂ y2r2) := fun hnw2 => by
              by_cases h2 : otherEnd G v₂ v2_2 = r₂
              · have hS4 := strongPath_self_avoid_ge_four hM₂ (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₂).card)
                refine ⟨adjImage (Finset.univ.filter (fun cv : Fin 5 => ∃ cr ∈ nonAdjSet x₂, cr ≠ cv ∧ cv ∈ M₂ cr)),
                  by rw [adj_image_eq_univ_of_card_ge_four hS4, Finset.card_univ, Fintype.card_fin]; omega, fun cw hcw => ?_⟩
                obtain ⟨cv2, hcv2S, ha2⟩ := mem_adjImage.mp hcw
                obtain ⟨_, cr2, hcr2_na, hne_c, hcv2M⟩ := Finset.mem_filter.mp hcv2S
                exact ⟨cr2, hcr2_na, cv2, hcv2M, ha2.symm, fun hout => absurd (by rw [h2]; simp [X, hr2T2]) hout,
                  fun _ => hne_c.symm, fun hout => absurd (by rw [hsym_v2r2.mp h2]; simp [X]) hout⟩
              · have hLr2 : 2 ≤ ((nonAdjSet x₂).erase (ef r₂ y2r2)).card := by
                  have ha := card_nonAdjSet x₂; have hb := card_erase_ge (A := nonAdjSet x₂) (ef r₂ y2r2); omega
                let S2 := (((nonAdjSet x₂).erase (ef r₂ y2r2)).biUnion M₂).erase (ef v₂ v2_2)
                have hS2_3 : 3 ≤ S2.card := by
                  dsimp only [S2]; have ha := strongPath_union_ge_four hM₂ hLr2
                  have hb := card_erase_ge (A := ((nonAdjSet x₂).erase (ef r₂ y2r2)).biUnion M₂) (ef v₂ v2_2); omega
                refine ⟨adjImage S2, card_adj_image_ge_four hS2_3, fun cw hcw => ?_⟩
                obtain ⟨cv2, hcv2E, ha2⟩ := mem_adjImage.mp hcw
                obtain ⟨hcv2_ne, hcv2U⟩ := Finset.mem_erase.mp hcv2E
                obtain ⟨cr2, hcr2E, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
                obtain ⟨hcr2_ne, hcr2_na⟩ := Finset.mem_erase.mp hcr2E
                exact ⟨cr2, hcr2_na, cv2, hcv2M, ha2.symm, fun _ => hcv2_ne, fun h => absurd h h2, fun _ => hcr2_ne⟩
            by_cases hwr1 : otherEnd G w w2 = r₁
            · obtain ⟨C₂, hC2, hC2_spec⟩ := hside2 (fun h => hr12_ne (hwr1.symm.trans h))
              obtain ⟨cw, hcw2, hcw_na⟩ := fin5_inter_nonempty
                (by rw [card_nonAdjSet]; omega : 6 ≤ C₂.card + (nonAdjSet (ef v₁ v1_2)).card)
              obtain ⟨cr2, hcr2_na, cv2, hcv2M, ha2, hv2_e, hv2_r2, hr2_e⟩ := hC2_spec cw hcw2
              have hLr1 : 2 ≤ ((nonAdjSet x₁).erase cw).card := by
                have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) cw; omega
              obtain ⟨cv1, hcv1_adj, hcv1U⟩ := fin5_inter_nonempty
                (by rw [card_adjSet]; have := strongPath_union_ge_four hM₁ hLr1; omega :
                  6 ≤ (adjSet cw).card + (((nonAdjSet x₁).erase cw).biUnion M₁).card)
              obtain ⟨cr1, hcr1E, hcv1M⟩ := Finset.mem_biUnion.mp hcv1U
              obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
              have hcv1_ne : cv1 ≠ ef v₁ v1_2 := fun h => (mem_nonAdjSet.mp hcw_na) (h ▸ (mem_adjSet.mp hcv1_adj).symm)
              exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M (mem_adjSet.mp hcv1_adj) ha2
                (fun hout => absurd (by rw [hwr1]; simp [X, hr1T1]) hout) (fun _ => hcr1_ne.symm)
                (fun h => absurd (hwr1.symm.trans h) hr12_ne)
                (fun _ => hcv1_ne) (fun h => absurd h hv1v2)
                (fun h => absurd ((hsym_v1r1.mp h).symm.trans (hsym_wr1.mp hwr1)) hnew1.symm) (fun h => absurd h hv1r2)
                hv2_e (fun h => absurd (hsym_v2r1.mp h) hr1v2) hv2_r2
                (fun hout => absurd (by rw [hsym_wr1.mp hwr1]; simp [X]) hout) (fun h => absurd h hr1r2) hr2_e
            · by_cases hwr2 : otherEnd G w w2 = r₂
              · obtain ⟨C₁, hC1, hC1_spec⟩ := hside1 hwr1
                obtain ⟨cw, hcw1, hcw_na⟩ := fin5_inter_nonempty
                  (by rw [card_nonAdjSet]; omega : 6 ≤ C₁.card + (nonAdjSet (ef v₂ v2_2)).card)
                obtain ⟨cr1, hcr1_na, cv1, hcv1M, ha1, hv1_e, hv1_r1, hr1_e⟩ := hC1_spec cw hcw1
                have hLr2 : 2 ≤ ((nonAdjSet x₂).erase cw).card := by
                  have ha := card_nonAdjSet x₂; have hb := card_erase_ge (A := nonAdjSet x₂) cw; omega
                obtain ⟨cv2, hcv2_adj, hcv2U⟩ := fin5_inter_nonempty
                  (by rw [card_adjSet]; have := strongPath_union_ge_four hM₂ hLr2; omega :
                    6 ≤ (adjSet cw).card + (((nonAdjSet x₂).erase cw).biUnion M₂).card)
                obtain ⟨cr2, hcr2E, hcv2M⟩ := Finset.mem_biUnion.mp hcv2U
                obtain ⟨hcr2_ne, hcr2_na⟩ := Finset.mem_erase.mp hcr2E
                have hcv2_ne : cv2 ≠ ef v₂ v2_2 := fun h => (mem_nonAdjSet.mp hcw_na) (h ▸ (mem_adjSet.mp hcv2_adj).symm)
                exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1 (mem_adjSet.mp hcv2_adj)
                  (fun hout => absurd (by rw [hwr2]; simp [X, hr2T2]) hout) (fun h => absurd h hwr1) (fun _ => hcr2_ne.symm)
                  hv1_e (fun h => absurd h hv1v2) hv1_r1 (fun h => absurd h hv1r2)
                  (fun _ => hcv2_ne) (fun h => absurd (hsym_v2r1.mp h) hr1v2)
                  (fun h => absurd ((hsym_v2r2.mp h).symm.trans (hsym_wr2.mp hwr2)) hnew2.symm)
                  hr1_e (fun h => absurd h hr1r2) (fun hout => absurd (by rw [hsym_wr2.mp hwr2]; simp [X]) hout)
              · obtain ⟨C₁, hC1, hC1_spec⟩ := hside1 hwr1
                obtain ⟨C₂, hC2, hC2_spec⟩ := hside2 hwr2
                have hAw4 : 4 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef w w2)).card := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                obtain ⟨cw, hcwE, hcw1, hcw2⟩ := fin5_three_inter_nonempty hAw4 hC1 (by omega : 3 ≤ C₂.card)
                obtain ⟨cr1, hcr1_na, cv1, hcv1M, ha1, hv1_e, hv1_r1, hr1_e⟩ := hC1_spec cw hcw1
                obtain ⟨cr2, hcr2_na, cv2, hcv2M, ha2, hv2_e, hv2_r2, hr2_e⟩ := hC2_spec cw hcw2
                exact hglue_disj cr1 cr2 cw cv1 cv2 hcr1_na hcv1M hcr2_na hcv2M ha1 ha2
                  (fun _ => (Finset.mem_erase.mp hcwE).1) (fun h => absurd h hwr1) (fun h => absurd h hwr2)
                  hv1_e (fun h => absurd h hv1v2) hv1_r1 (fun h => absurd h hv1r2)
                  hv2_e (fun h => absurd (hsym_v2r1.mp h) hr1v2) hv2_r2 hr1_e (fun h => absurd h hr1r2) hr2_e

/-- **Hub Reduction H3:** No `(2, 0, 0)`-vertex is adjacent (`tLen = 0`) to two distinct vertices
each of which is `(2, 2, 0)` or semi-bad `(2, 1, 0)`. -/
theorem no_H3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v₁ v₂ : V}
    (hw : is200 G w)
    (hv₁ : is220 G v₁ ∨ isSemiBad210 G hM v₁)
    (hv₂ : is220 G v₂ ∨ isSemiBad210 G hM v₂)
    (hne12 : v₁ ≠ v₂) (hw1 : G.Adj w v₁) (hw2 : G.Adj w v₂) : False := by
  rcases hv₁ with h1 | h1 <;> rcases hv₂ with h2 | h2
  · exact no_H3_220_220 hM hw h1 h2 hne12 hw1 hw2
  · exact no_H3_220_sb hM hw h1 h2 hne12 hw1 hw2
  · exact no_H3_220_sb hM hw h2 h1 hne12.symm hw2 hw1
  · exact no_H3_sb_sb hM hw h1 h2 hne12 hw1 hw2

end PentagonThreeCycle
