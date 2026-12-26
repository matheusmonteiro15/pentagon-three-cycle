module

public import PentagonThreeCycle.HomC5Hubs

/-!
# Hub Reduction H5: Forbidden `(1, 1, 0)`-Hubs with a Heavy `1`-Thread

Proves `no_H5`: in a minimum counterexample `MinC5 G`, no `(1, 1, 0)`-vertex `w` with a heavy
`1`-thread is `0`-adjacent to a `(2, 2, 0)`-vertex or a semi-bad `(2, 1, 0)`-vertex `v`.
-/

@[expose] public section

open SimpleGraph
open scoped Classical

namespace PentagonThreeCycle

/-- Combining `StrongRow` with `strongPath_two_exits_triple` / `strongPath_two_exits_erase_triple`. -/
lemma strongPath_two_exits_strongRow {Mw Mv : Fin 5 → Finset (Fin 5)}
    (hMw : StrongPath Mw) (hMv : StrongPath Mv) {R : Finset (Fin 5)} (hR : StrongRow R)
    (zv : Fin 5) {A : Finset (Fin 5)} (hA : 3 ≤ A.card) :
    ∃ x ∈ A, ∃ cw ∈ Mw x ∩ R, ∃ cv ∈ Mv x, cv ≠ zv ∧ (cycleGraph 5).Adj cw cv := by
  rcases hR with h4 | ⟨c, rfl⟩
  · obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four h4
    obtain ⟨x, hx, cw, hcwM, hcwz, cv, hcvM, hcvz, hadj⟩ :=
      strongPath_two_exits_erase_triple hMw hMv z zv hA
    exact ⟨x, hx, cw, Finset.mem_inter.mpr ⟨hcwM, hz cw hcwz⟩, cv, hcvM, hcvz, hadj⟩
  · exact strongPath_two_exits_triple hMw hMv c zv hA

/-- Helper: extract the heavy `1`-thread `w1`, second `1`-thread `w2`, and `0`-neighbour `v` of a
`(1, 1, 0)`-vertex `w` with a heavy dart adjacent to `v ∈ V3 G`. -/
lemma extract_110_heavy_at {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v : V}
    (hw : is110 G w) (hheavy : ∃ y, isHeavyDart G hM w y)
    (hv3 : 3 ≤ G.degree v) (hwv : G.Adj w v) :
    ∃ w1 w2 : V,
      G.Adj w w1 ∧ G.Adj w w2 ∧ tLen G w w1 = 1 ∧ tLen G w w2 = 1 ∧
      w1 ≠ w2 ∧ isHeavyDart G hM w w1 ∧
      ∀ y, G.Adj w y → y = w1 ∨ y = w2 ∨ y = v := by
  obtain ⟨y1a, y1b, y0, hya, hyb, _, hta, htb, ht0, hneab, _, _, hall⟩ := extract_110 hM hw
  have htwv0 : tLen G w v = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hwv).mpr hv3
  have hy0_eq : y0 = v := by
    rcases hall v hwv with h | h | h
    · rw [h, hta] at htwv0; omega
    · rw [h, htb] at htwv0; omega
    · exact h.symm
  obtain ⟨yh, hyh⟩ := hheavy
  rcases hall yh hyh.1 with h | h | h
  · refine ⟨y1a, y1b, hya, hyb, hta, htb, hneab, h ▸ hyh, fun y hy => ?_⟩
    rcases hall y hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hy0_eq)
  · refine ⟨y1b, y1a, hyb, hya, htb, hta, hneab.symm, h ▸ hyh, fun y hy => ?_⟩
    rcases hall y hy with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hy0_eq)
  · have := hyh.2.1; rw [h, ht0] at this; omega

/-- Helper: if a `2`-thread from `a` enters `compB G hM r` (`is211 G r`), its endpoint MUST be `r`. -/
lemma otherEnd_t2_eq_root_of_mem_compB' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {r a y : V}
    (hr : is211 G r) (ha3 : 3 ≤ G.degree a) (hay : G.Adj a y) (ht2 : tLen G a y = 2)
    (hin : otherEnd G a y ∈ compB G hM r) : otherEnd G a y = r := by
  by_contra hner
  have h111 := activeB_erase_root_111 hM hr (Finset.mem_erase.mpr ⟨hner, hin⟩)
  have hpr_adj : G.Adj (otherEnd G a y) (otherPrev G a y) := otherDart_adj G hay
  have hpr_t2 : tLen G (otherEnd G a y) (otherPrev G a y) = 2 := by
    rw [tLen_otherDart G hM.minDeg_ge_two ha3 hay, ht2]
  have := tLen_eq_one_of_is111 hM h111 hpr_adj; omega

/-- **H5a:** No `(1, 1, 0)`-vertex `w` with a heavy `1`-thread is `0`-adjacent to a `(2, 2, 0)`-vertex `v`. -/
theorem no_H5_220 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v : V}
    (hw : is110 G w) (hheavy : ∃ y, isHeavyDart G hM w y)
    (hv : is220 G v) (hwv : G.Adj w v) : False := by
  have hne : w ≠ v := G.ne_of_adj hwv
  obtain ⟨w1, w2, hw1, hw2, hwt1, hwt2, hne12, hw1_heavy, hw_all⟩ :=
    extract_110_heavy_at hM hw hheavy (by have := hv.1; omega) hwv
  obtain ⟨v2a, v2b, v0, hv2a, hv2b, _, hv2at, hv2bt, _, _, _, _, hv_all⟩ := extract_220 hM hv
  have htwv0 : tLen G w v = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hwv).mpr (by have := hv.1; omega)
  have htvw0 : tLen G v w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv.1; omega) hwv.symm).mpr (by have := hw.1; omega)
  have hv0_eq : v0 = w := by
    rcases hv_all w hwv.symm with h | h | h
    · rw [h, hv2at] at htvw0; omega
    · rw [h, hv2bt] at htvw0; omega
    · exact h.symm
  have hw_notVB : w ∉ VB G := not_mem_VB_of_tLen_zero hM hwv htwv0
  have hv_notVB : v ∉ VB G := not_mem_VB_of_tLen_zero hM hwv.symm htvw0
  obtain ⟨r₁, hr1_211, hu1_in, hy1_adj, hy1_t1, hy1_end, hw_notT1⟩ :=
    heavyDart_exit hM (by have := hw.1; omega) hw_notVB hw1_heavy
  let T₁ := compB G hM r₁
  let u1 := otherEnd G w w1
  let y1 := otherPrev G w w1
  have hv_notT1 : v ∉ T₁ := fun h => hv_notVB (compB_subset_VB G hM r₁ h)
  obtain ⟨_, _, y2r1, _, _, hy2r1, _, _, hy2r1_t, _, _, _, _⟩ := extract_211_darts hM hr1_211
  have hr1T1 : r₁ ∈ T₁ := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr1_211))
  have hy2r1_notT1 : otherEnd G r₁ y2r1 ∉ T₁ := otherEnd_t2_not_mem_compB hM hr1_211 hy2r1 hy2r1_t
  have hw2_new : otherEnd G w w2 ≠ w := hM.no_loop_thread ((mem_V3 G).mpr (by have := hw.1; omega)) hw2
  have hw2_nev : otherEnd G w w2 ≠ v := fun h =>
    hM.no_1thread_of_adj ((mem_V3 G).mpr (by have := hw.1; omega)) hw2 hwt2 (h.symm ▸ hwv)
  let X : Finset V := insert w (insert v T₁)
  have hX : X ⊆ V3 G := by
    intro x hx; simp only [X, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxT
    · exact (mem_V3 G).mpr (by have := hw.1; omega)
    · exact (mem_V3 G).mpr (by have := hv.1; omega)
    · exact VB_subset_V3 G (compB_subset_VB G hM r₁ hxT)
  obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨w, by simp [X]⟩
  let ef := extF hM hX f
  let Av := Finset.univ.filter (fun c : Fin 5 =>
    (otherEnd G v v2a ∉ X → c ≠ ef v v2a) ∧ (otherEnd G v v2b ∉ X → c ≠ ef v v2b))
  have hAv3 : 3 ≤ Av.card := by
    have hsub : ((Finset.univ : Finset (Fin 5)).erase (ef v v2a)).erase (ef v v2b) ⊆ Av := fun c hc => by
      obtain ⟨hb, ha⟩ := Finset.mem_erase.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp ha).1, fun _ => hb⟩
    have h1 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    have h2 := card_erase_ge (A := Finset.univ) (ef v v2a)
    have h3 := card_erase_ge (A := (Finset.univ : Finset (Fin 5)).erase (ef v v2a)) (ef v v2b)
    have h4 := Finset.card_le_card hsub; omega
  have hAv4_of_r1v : otherEnd G r₁ y2r1 = v → 4 ≤ Av.card := fun hr1v => by
    have hv_to_r : otherEnd G v v2a = r₁ ∨ otherEnd G v v2b = r₁ := by
      have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hr1_211.1; omega) hy2r1
      have hpa : G.Adj v (otherPrev G r₁ y2r1) := hr1v ▸ otherDart_adj G hy2r1
      have hpt : tLen G v (otherPrev G r₁ y2r1) = 2 := by
        rw [← hr1v, tLen_otherDart G hM.minDeg_ge_two (by have := hr1_211.1; omega) hy2r1, hy2r1_t]
      rcases hv_all _ hpa with hp | hp | hp
      · left; rw [← hp, ← hr1v]; exact congrArg Prod.fst ho
      · right; rw [← hp, ← hr1v]; exact congrArg Prod.fst ho
      · rw [hp, hv0_eq, htvw0] at hpt; omega
    rcases hv_to_r with ha | hb
    · have hsub : (Finset.univ : Finset (Fin 5)).erase (ef v v2b) ⊆ Av := fun c hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun h => absurd (by rw [ha]; simp [X, hr1T1]) h,
          fun _ => (Finset.mem_erase.mp hc).1⟩
      have h1 : ((Finset.univ : Finset (Fin 5)).erase (ef v v2b)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hsub; omega
    · have hsub : (Finset.univ : Finset (Fin 5)).erase (ef v v2a) ⊆ Av := fun c hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun _ => (Finset.mem_erase.mp hc).1,
          fun h => absurd (by rw [hb]; simp [X, hr1T1]) h⟩
      have h1 : ((Finset.univ : Finset (Fin 5)).erase (ef v v2a)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hsub; omega
  -- Glue helper!
  have hglue : ∀ (cw cv : Fin 5) (cT : V → Fin 5),
      (cycleGraph 5).Adj cw cv → cv ∈ Av →
      (otherEnd G r₁ y2r1 ∉ X → cT r₁ ≠ ef r₁ y2r1) →
      (otherEnd G r₁ y2r1 = v → cT r₁ ≠ cv) →
      ¬ (cycleGraph 5).Adj (cT u1) cw →
      (otherEnd G w w2 ∉ T₁ → ¬ (cycleGraph 5).Adj cw (ef w w2)) →
      (otherEnd G w w2 ∈ T₁ → ¬ (cycleGraph 5).Adj (cT (otherEnd G w w2)) cw) →
      (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∈ T₁ →
        ¬ (cycleGraph 5).Adj (cT u) (cT (otherEnd G u y))) →
      (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₁ →
        (u, y) ≠ (u1, y1) →
        (otherEnd G w w2 ∈ T₁ → (u, y) ≠ (otherEnd G w w2, otherPrev G w w2)) →
        ¬ (cycleGraph 5).Adj (cT u) (ef u y)) →
      False := by
    intro cw cv cT hadj hcv hr_ext hr_v hc1 hw2_ext hw2_in hTint hText'
    obtain ⟨hva, hvb⟩ := (Finset.mem_filter.mp hcv).2
    let cX : V → Fin 5 := fun x => if x = w then cw else if x = v then cv else cT x
    have hT_cX : ∀ u ∈ T₁, cX u = cT u := fun u hu => by
      have huw : u ≠ w := fun h => hw_notT1 (h ▸ hu)
      have huv : u ≠ v := fun h => hv_notT1 (h ▸ hu)
      simp only [cX, huw, huv, ↓reduceIte]
    refine hM.no_extend_on_X hX f cX ?_ ?_
    · intro u hu y huy hend
      simp only [X, Finset.mem_insert] at hu
      rcases hu with hu | hu | huT
      · subst u
        rcases hw_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, ↓reduceIte, hwt1, threadCompat]
          rw [show (if otherEnd G w w1 = w then cw else if otherEnd G w w1 = v then cv else cT (otherEnd G w w1)) =
            cT u1 from hT_cX u1 hu1_in]
          exact fun h => hc1 h.symm
        · simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | hT
          · exact absurd h hw2_new
          · exact absurd h hw2_nev
          · simp only [cX, ↓reduceIte, hwt2, threadCompat]
            rw [show (if otherEnd G w w2 = w then cw else if otherEnd G w w2 = v then cv else cT (otherEnd G w w2)) =
              cT (otherEnd G w w2) from hT_cX _ hT]
            exact fun h => hw2_in hT h.symm
        · rw [htwv0, otherEnd_of_tLen_zero G htwv0]
          simp only [cX, ↓reduceIte, hne.symm, threadCompat]; exact hadj
      · subst u
        rcases hv_all y huy with hy | hy | hy <;> subst y
        · simp only [cX, hne.symm, ↓reduceIte, hv2at, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | hT
          · exact absurd h (otherEnd_t2_ne_of_cnt0 hM (by have := hv.1; omega) huy hv2at (cnt2_eq_zero_of_is110 hM hw))
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · have her := otherEnd_t2_eq_root_of_mem_compB' hM hr1_211 (by have := hv.1; omega) huy hv2at hT
            rw [her, show (if r₁ = w then cw else if r₁ = v then cv else cT r₁) = cT r₁ from hT_cX r₁ hr1T1]
            exact (hr_v (otherEnd_t2_symm_of_cnt1 hM (by have := hv.1; omega) huy hv2at her hr1_211.2.1 hy2r1 hy2r1_t).2).symm
        · simp only [cX, hne.symm, ↓reduceIte, hv2bt, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with h | h | hT
          · exact absurd h (otherEnd_t2_ne_of_cnt0 hM (by have := hv.1; omega) huy hv2bt (cnt2_eq_zero_of_is110 hM hw))
          · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
          · have her := otherEnd_t2_eq_root_of_mem_compB' hM hr1_211 (by have := hv.1; omega) huy hv2bt hT
            rw [her, show (if r₁ = w then cw else if r₁ = v then cv else cT r₁) = cT r₁ from hT_cX r₁ hr1T1]
            exact (hr_v (otherEnd_t2_symm_of_cnt1 hM (by have := hv.1; omega) huy hv2bt her hr1_211.2.1 hy2r1 hy2r1_t).2).symm
        · rw [hv0_eq, htvw0, otherEnd_of_tLen_zero G htvw0]
          simp only [cX, hne.symm, ↓reduceIte, threadCompat]; exact hadj.symm
      · rw [hT_cX u huT]
        rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t huT huy with ht1 | ⟨hur, hyr⟩
        · simp only [ht1, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with hw_e | hv_e | hT_e
          · simp only [cX, hw_e, ↓reduceIte]
            rcases otherDart_t1_eq_of_is110 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ huT)))
                huy ht1 hw_e htwv0 hw_all with ho | ho
            · rw [show u = u1 from congrArg Prod.fst ho]; exact hc1
            · have hu_eq : u = otherEnd G w w2 := congrArg Prod.fst ho
              have hin : otherEnd G w w2 ∈ T₁ := hu_eq ▸ huT
              rw [hu_eq]; exact hw2_in hin
          · exact absurd hv_e (otherEnd_t1_ne_of_cnt0 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ huT)))
              huy ht1 (cnt1_eq_zero_of_is220 hM hv))
          · rw [hT_cX _ hT_e]; exact hTint u huT y huy ht1 hT_e
        · subst u; subst y
          simp only [hy2r1_t, threadCompat]
          simp only [X, Finset.mem_insert] at hend
          rcases hend with hw_e | hv_e | hT_e
          · exact absurd hw_e (otherEnd_t2_ne_of_cnt0 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t (cnt2_eq_zero_of_is110 hM hw))
          · simp only [cX, hv_e, hne.symm, ↓reduceIte]; exact hr_v hv_e
          · exact absurd hT_e hy2r1_notT1
    · intro u hu y huy hout
      rw [← extF_eq hM hX f hu huy hout]
      simp only [X, Finset.mem_insert] at hu
      rcases hu with hu | hu | huT
      · subst u
        simp only [cX, ↓reduceIte]
        rcases hw_all y huy with hy | hy | hy <;> subst y
        · exfalso; apply hout; simp [X, T₁, hu1_in]
        · simp only [hwt2, threadCompat]; exact hw2_ext (fun hT => hout (by simp [X, hT]))
        · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htwv0]; simp [X]
      · subst u
        simp only [cX, hne.symm, ↓reduceIte]
        rcases hv_all y huy with hy | hy | hy <;> subst y
        · simp only [hv2at, threadCompat]; exact hva hout
        · simp only [hv2bt, threadCompat]; exact hvb hout
        · exfalso; apply hout; rw [hv0_eq, otherEnd_of_tLen_zero G htvw0]; simp [X]
      · rw [hT_cX u huT]
        rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t huT huy with ht1 | ⟨hur, hyr⟩
        · simp only [ht1, threadCompat]
          have houtT : otherEnd G u y ∉ T₁ := fun h => hout (by simp [X, h])
          refine hText' u huT y huy ht1 houtT ?_ ?_
          · intro heq; apply hout
            have h1 : u = u1 := congrArg Prod.fst heq; have h2 : y = y1 := congrArg Prod.snd heq
            subst u; subst y; rw [hy1_end]; simp [X]
          · intro _ heq; apply hout
            have h1 : u = otherEnd G w w2 := congrArg Prod.fst heq
            have h2 : y = otherPrev G w w2 := congrArg Prod.snd heq
            subst u; subst y
            have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2
            rw [show otherEnd G (otherEnd G w w2) (otherPrev G w w2) = w from congrArg Prod.fst ho]
            simp [X]
        · subst u; subst y
          simp only [hy2r1_t, threadCompat]; exact hr_ext hout
  by_cases hw2T : otherEnd G w w2 ∈ T₁
  · -- Case 1B: w2 enters T₁! Apply activeTree_two_exits!
    let u2 := otherEnd G w w2
    let y2 := otherPrev G w w2
    have hy2_adj : G.Adj u2 y2 := otherDart_adj G hw2
    have hy2_t1 : tLen G u2 y2 = 1 := by
      rw [tLen_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2, hwt2]
    have hy2_end : otherEnd G u2 y2 = w :=
      congrArg Prod.fst (otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2)
    have hne_12d : (u1, y1) ≠ (u2, y2) := fun heq => by
      have ho1 := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw1
      have ho2 := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2
      have h1 : u1 = u2 := congrArg Prod.fst heq; have h2 : y1 = y2 := congrArg Prod.snd heq
      have heq' : otherDart G u1 y1 = otherDart G u2 y2 := by rw [h1, h2]
      rw [ho1, ho2] at heq'
      exact hne12 (congrArg Prod.snd heq')
    rcases activeTree_two_exits hM hr1_211 u1 y1 u2 y2 hu1_in hy1_adj hy1_t1 (hy1_end.symm ▸ hw_notT1)
        hw2T hy2_adj hy2_t1 (hy2_end.symm ▸ hw_notT1) hne_12d ef with
      ⟨M1, M2, hM1, hM2, hText⟩ | ⟨x₁, M0, M1, M2, hM0, hM1, hM2, hText⟩
    · by_cases hr1v : otherEnd G r₁ y2r1 = v
      · obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four (hAv4_of_r1v hr1v)
        obtain ⟨cw, hcwI⟩ := Finset.card_pos.mp (by have := strongPath_inter_nonempty hM1 hM2 z; omega : 0 < (M1 z ∩ M2 z).card)
        obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
        have hrem : 1 ≤ ((adjSet cw).erase z).card := by
          have h1 := card_adjSet cw; have h2 := card_erase_ge (A := adjSet cw) z; omega
        obtain ⟨cv, hcvE⟩ := Finset.card_pos.mp hrem
        obtain ⟨hcv_nez, hcv_adj⟩ := Finset.mem_erase.mp hcvE
        obtain ⟨cT, hcr, hc1, hc2, hTint, hText'⟩ := hText z cw cw hcw1 hcw2
        exact hglue cw cv cT (mem_adjSet.mp hcv_adj) (hz cv hcv_nez)
          (fun hout => absurd (by rw [hr1v]; simp [X]) hout) (fun _ => hcr ▸ hcv_nez.symm)
          hc1 (fun h => absurd hw2T h) (fun _ => hc2) hTint
          (fun u hu y huy ht1 hout hne1 hne2 => hText' u hu y huy ht1 hout hne1 (hne2 hw2T))
      · let A := (Finset.univ : Finset (Fin 5)).erase (ef r₁ y2r1)
        have hA4 : 4 ≤ A.card := by
          dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        let Sw := A.biUnion (fun cr => M1 cr ∩ M2 cr)
        have hSw3 : 3 ≤ Sw.card := strongPath_inter_biUnion_ge_three hM1 hM2 hA4
        obtain ⟨cw, hcwU, cv, hcv, hadj⟩ := exists_adj_between
          (by have := card_adj_image_ge_four hSw3; omega : 6 ≤ (adjImage Sw).card + Av.card)
        obtain ⟨cr, hcrE, hcwI⟩ := Finset.mem_biUnion.mp hcwU
        obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
        obtain ⟨cT, hcr, hc1, hc2, hTint, hText'⟩ := hText cr cw cw hcw1 hcw2
        exact hglue cw cv cT hadj hcv (fun _ => hcr ▸ (Finset.mem_erase.mp hcrE).1)
          (fun h => absurd h hr1v) hc1 (fun h => absurd hw2T h) (fun _ => hc2) hTint
          (fun u hu y huy ht1 hout hne1 hne2 => hText' u hu y huy ht1 hout hne1 (hne2 hw2T))
    · by_cases hr1v : otherEnd G r₁ y2r1 = v
      · obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four (hAv4_of_r1v hr1v)
        obtain ⟨cr, hcr_na, hcr_ok⟩ := exists_cr_not_dist2 x₁ z
        obtain ⟨x, hxM0⟩ := Finset.card_pos.mp (by have := strongPath_card_ge_three hM0 cr; omega : 0 < (M0 cr).card)
        obtain ⟨cw, hcwI⟩ := Finset.card_pos.mp (by have := strongPath_inter_nonempty hM1 hM2 x; omega : 0 < (M1 x ∩ M2 x).card)
        obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
        obtain ⟨cv, hadj, hcv_necr, hcv_nez⟩ := hcr_ok cw
        obtain ⟨cT, hcr, hc1, hc2, hTint, hText'⟩ := hText cr hcr_na x hxM0 cw hcw1 cw hcw2
        exact hglue cw cv cT hadj (hz cv hcv_nez)
          (fun hout => absurd (by rw [hr1v]; simp [X]) hout) (fun _ => hcr ▸ hcv_necr.symm)
          hc1 (fun h => absurd hw2T h) (fun _ => hc2) hTint
          (fun u hu y huy ht1 hout hne1 hne2 => hText' u hu y huy ht1 hout hne1 (hne2 hw2T))
      · have hL1 : 2 ≤ ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
          have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
        let A := ((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M0
        have hA4 : 4 ≤ A.card := strongPath_union_ge_four hM0 hL1
        let Sw := A.biUnion (fun x => M1 x ∩ M2 x)
        have hSw3 : 3 ≤ Sw.card := strongPath_inter_biUnion_ge_three hM1 hM2 hA4
        obtain ⟨cw, hcwU, cv, hcv, hadj⟩ := exists_adj_between
          (by have := card_adj_image_ge_four hSw3; omega : 6 ≤ (adjImage Sw).card + Av.card)
        obtain ⟨x, hxA, hcwI⟩ := Finset.mem_biUnion.mp hcwU
        obtain ⟨cr, hcrE, hxM0⟩ := Finset.mem_biUnion.mp hxA
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
        obtain ⟨cT, hcr, hc1, hc2, hTint, hText'⟩ := hText cr hcr_na x hxM0 cw hcw1 cw hcw2
        exact hglue cw cv cT hadj hcv (fun _ => hcr ▸ hcr_ne) (fun h => absurd h hr1v)
          hc1 (fun h => absurd hw2T h) (fun _ => hc2) hTint
          (fun u hu y huy ht1 hout hne1 hne2 => hText' u hu y huy ht1 hout hne1 (hne2 hw2T))
  · -- Case 1A: w2 leaves T₁! Apply activeTree_one_exit!
    obtain ⟨x₁, M₁, hM₁, hText⟩ :=
      activeTree_one_exit hM hr1_211 u1 y1 hu1_in hy1_adj hy1_t1 (hy1_end.symm ▸ hw_notT1) ef
    by_cases hr1v : otherEnd G r₁ y2r1 = v
    · obtain ⟨cr, hcr_na, cw, hcwI, cv, hcv, hcv_ne, hadj⟩ :=
        strongPath_adj_avoiding_root hM₁ (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₁).card)
          (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet (ef w w2)).card) (hAv4_of_r1v hr1v)
      obtain ⟨hcwM, hcwNA⟩ := Finset.mem_inter.mp hcwI
      obtain ⟨cT, hcr, hc1, hTint, hText'⟩ := hText cr hcr_na cw hcwM
      exact hglue cw cv cT hadj hcv (fun hout => absurd (by rw [hr1v]; simp [X]) hout)
        (fun _ => hcr ▸ hcv_ne.symm) hc1 (fun _ h => (mem_nonAdjSet.mp hcwNA) h.symm)
        (fun h => absurd h hw2T) hTint (fun u hu y huy ht1 hout hne1 _ => hText' u hu y huy ht1 hout hne1)
    · have hL1 : 2 ≤ ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
        have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
      let Sw := (((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M₁) ∩ nonAdjSet (ef w w2)
      have hSw2 : 2 ≤ Sw.card := by
        dsimp only [Sw]
        have ha := strongPath_union_ge_four hM₁ hL1
        have hb := card_nonAdjSet (ef w w2)
        have hc := card_inter_ge (A := ((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M₁) (B := nonAdjSet (ef w w2))
        omega
      obtain ⟨cw, hcwI, cv, hcv, hadj⟩ := exists_adj_between
        (by have := card_adj_image_ge_three hSw2; omega : 6 ≤ (adjImage Sw).card + Av.card)
      obtain ⟨hcwU, hcwNA⟩ := Finset.mem_inter.mp hcwI
      obtain ⟨cr, hcrE, hcwM⟩ := Finset.mem_biUnion.mp hcwU
      obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
      obtain ⟨cT, hcr, hc1, hTint, hText'⟩ := hText cr hcr_na cw hcwM
      exact hglue cw cv cT hadj hcv (fun _ => hcr ▸ hcr_ne) (fun h => absurd h hr1v)
        hc1 (fun _ h => (mem_nonAdjSet.mp hcwNA) h.symm)
        (fun h => absurd h hw2T) hTint (fun u hu y huy ht1 hout hne1 _ => hText' u hu y huy ht1 hout hne1)

/-- **H5b:** No `(1, 1, 0)`-vertex `w` with a heavy `1`-thread is `0`-adjacent to a semi-bad `(2, 1, 0)`-vertex `v`. -/
theorem no_H5_sb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v : V}
    (hw : is110 G w) (hheavy : ∃ y, isHeavyDart G hM w y)
    (hv : isSemiBad210 G hM v) (hwv : G.Adj w v) : False := by
  have hne : w ≠ v := G.ne_of_adj hwv
  obtain ⟨w1, w2, hw1, hw2, hwt1, hwt2, hne12, hw1_heavy, hw_all⟩ :=
    extract_110_heavy_at hM hw hheavy (by have := hv.1.1; omega) hwv
  obtain ⟨v2, v1, v0, hv2, hv1, _, hvt2, hvt1, _, _, _, _, hv_all⟩ := extract_210 hM hv.1
  have htwv0 : tLen G w v = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hw.1; omega) hwv).mpr (by have := hv.1.1; omega)
  have htvw0 : tLen G v w = 0 :=
    (tLen_eq_zero_iff G hM.minDeg_ge_two (by have := hv.1.1; omega) hwv.symm).mpr (by have := hw.1; omega)
  have hv0_eq : v0 = w := by
    rcases hv_all w hwv.symm with h | h | h
    · rw [h, hvt2] at htvw0; omega
    · rw [h, hvt1] at htvw0; omega
    · exact h.symm
  have hw_notVB : w ∉ VB G := not_mem_VB_of_tLen_zero hM hwv htwv0
  have hv_notVB : v ∉ VB G := not_mem_VB_of_tLen_zero hM hwv.symm htvw0
  have hv1_heavy : isHeavyDart G hM v v1 := by
    obtain ⟨yh, hyh⟩ := hv.2
    rcases hv_all yh hyh.1 with rfl | rfl | rfl
    · have := hyh.2.1; omega
    · exact hyh
    · have := hyh.2.1; omega
  obtain ⟨r₁, hr1_211, hu1_in, hy1_adj, hy1_t1, hy1_end, hw_notT1⟩ :=
    heavyDart_exit hM (by have := hw.1; omega) hw_notVB hw1_heavy
  obtain ⟨r₃, hr3_211, hu3_in, hy3_adj, hy3_t1, hy3_end, hv_notT3⟩ :=
    heavyDart_exit hM (by have := hv.1.1; omega) hv_notVB hv1_heavy
  let T₁ := compB G hM r₁
  let T₃ := compB G hM r₃
  let u1 := otherEnd G w w1
  let y1 := otherPrev G w w1
  let u3 := otherEnd G v v1
  let y3 := otherPrev G v v1
  have hv_notT1 : v ∉ T₁ := fun h => hv_notVB (compB_subset_VB G hM r₁ h)
  have hw_notT3 : w ∉ T₃ := fun h => hw_notVB (compB_subset_VB G hM r₃ h)
  obtain ⟨_, _, y2r1, _, _, hy2r1, _, _, hy2r1_t, _, _, _, _⟩ := extract_211_darts hM hr1_211
  obtain ⟨_, _, y2r3, _, _, hy2r3, _, _, hy2r3_t, _, _, _, _⟩ := extract_211_darts hM hr3_211
  have hr1T1 : r₁ ∈ T₁ := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr1_211))
  have hr3T3 : r₃ ∈ T₃ := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr3_211))
  have hw_ner1 : w ≠ r₁ := fun h => hw_notT1 (by rw [h]; exact hr1T1)
  have hv_ner1 : v ≠ r₁ := fun h => hv_notT1 (by rw [h]; exact hr1T1)
  have hw_ner3 : w ≠ r₃ := fun h => hw_notT3 (by rw [h]; exact hr3T3)
  have hv_ner3 : v ≠ r₃ := fun h => hv_notT3 (by rw [h]; exact hr3T3)
  have hy2r1_notT1 : otherEnd G r₁ y2r1 ∉ T₁ := otherEnd_t2_not_mem_compB hM hr1_211 hy2r1 hy2r1_t
  have hy2r3_notT3 : otherEnd G r₃ y2r3 ∉ T₃ := otherEnd_t2_not_mem_compB hM hr3_211 hy2r3 hy2r3_t
  have hw2_new : otherEnd G w w2 ≠ w := hM.no_loop_thread ((mem_V3 G).mpr (by have := hw.1; omega)) hw2
  have hw2_nev : otherEnd G w w2 ≠ v := fun h =>
    hM.no_1thread_of_adj ((mem_V3 G).mpr (by have := hw.1; omega)) hw2 hwt2 (h.symm ▸ hwv)
  have hne_13d : (u1, y1) ≠ (u3, y3) := fun heq => by
    have h1 : u1 = u3 := congrArg Prod.fst heq; have h2 : y1 = y3 := congrArg Prod.snd heq
    exact hne (hy1_end.symm.trans ((by rw [h1, h2] : otherEnd G u1 y1 = otherEnd G u3 y3).trans hy3_end))
  by_cases hTeq : T₁ = T₃
  · -- Case 2A: T₁ = T₃ (same active tree, r₁ = r₃)!
    have hr_eq : r₁ = r₃ := by
      by_contra hner
      have hr3_in : r₃ ∈ T₁ := hTeq ▸ hr3T3
      exact graphB_at_most_one_211 hM hr1_211 hr3_211 hner ((mem_compB hM).mp hr3_in).2
    subst hr_eq
    have hu3_in1 : u3 ∈ T₁ := hTeq ▸ hu3_in
    let X : Finset V := insert w (insert v T₁)
    have hX : X ⊆ V3 G := by
      intro x hx; simp only [X, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxT
      · exact (mem_V3 G).mpr (by have := hw.1; omega)
      · exact (mem_V3 G).mpr (by have := hv.1.1; omega)
      · exact VB_subset_V3 G (compB_subset_VB G hM r₁ hxT)
    obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨w, by simp [X]⟩
    let ef := extF hM hX f
    have hsym_vr1 : otherEnd G v v2 = r₁ ↔ otherEnd G r₁ y2r1 = v :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv.1.1; omega) hv2 hvt2 h hr1_211.2.1 hy2r1 hy2r1_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv.1.2.1 hv2 hvt2).2⟩
    -- Glue helper for T₁ = T₃!
    have hglue_same : ∀ (cw cv : Fin 5) (cT : V → Fin 5),
        (cycleGraph 5).Adj cw cv →
        (otherEnd G v v2 ∉ X → cv ≠ ef v v2) →
        (otherEnd G r₁ y2r1 ∉ X → cT r₁ ≠ ef r₁ y2r1) →
        (otherEnd G r₁ y2r1 = v → cT r₁ ≠ cv) →
        ¬ (cycleGraph 5).Adj (cT u1) cw → ¬ (cycleGraph 5).Adj (cT u3) cv →
        (otherEnd G w w2 ∉ T₁ → ¬ (cycleGraph 5).Adj cw (ef w w2)) →
        (otherEnd G w w2 ∈ T₁ → ¬ (cycleGraph 5).Adj (cT (otherEnd G w w2)) cw) →
        (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∈ T₁ →
          ¬ (cycleGraph 5).Adj (cT u) (cT (otherEnd G u y))) →
        (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₁ →
          (u, y) ≠ (u1, y1) → (u, y) ≠ (u3, y3) →
          (otherEnd G w w2 ∈ T₁ → (u, y) ≠ (otherEnd G w w2, otherPrev G w w2)) →
          ¬ (cycleGraph 5).Adj (cT u) (ef u y)) →
        False := by
      intro cw cv cT hadj hv_ext hr_ext hr_v hc1 hc3 hw2_ext hw2_in hTint hText'
      let cX : V → Fin 5 := fun x => if x = w then cw else if x = v then cv else cT x
      have hT_cX : ∀ u ∈ T₁, cX u = cT u := fun u hu => by
        have huw : u ≠ w := fun h => hw_notT1 (h ▸ hu)
        have huv : u ≠ v := fun h => hv_notT1 (h ▸ hu)
        simp only [cX, huw, huv, ↓reduceIte]
      refine hM.no_extend_on_X hX f cX ?_ ?_
      · intro u hu y huy hend
        simp only [X, Finset.mem_insert] at hu
        rcases hu with hu | hu | huT
        · subst u
          rcases hw_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, ↓reduceIte, hwt1, threadCompat]
            rw [show (if otherEnd G w w1 = w then cw else if otherEnd G w w1 = v then cv else cT (otherEnd G w w1)) =
              cT u1 from hT_cX u1 hu1_in]
            exact fun h => hc1 h.symm
          · simp only [X, Finset.mem_insert] at hend
            rcases hend with h | h | hT
            · exact absurd h hw2_new
            · exact absurd h hw2_nev
            · simp only [cX, ↓reduceIte, hwt2, threadCompat]
              rw [show (if otherEnd G w w2 = w then cw else if otherEnd G w w2 = v then cv else cT (otherEnd G w w2)) =
                cT (otherEnd G w w2) from hT_cX _ hT]
              exact fun h => hw2_in hT h.symm
          · rw [htwv0, otherEnd_of_tLen_zero G htwv0]
            simp only [cX, ↓reduceIte, hne.symm, threadCompat]; exact hadj
        · subst u
          rcases hv_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, hne.symm, ↓reduceIte, hvt2, threadCompat]
            simp only [X, Finset.mem_insert] at hend
            rcases hend with h | h | hT
            · exact absurd h (otherEnd_t2_ne_of_cnt0 hM (by have := hv.1.1; omega) huy hvt2 (cnt2_eq_zero_of_is110 hM hw))
            · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
            · have her := otherEnd_t2_eq_root_of_mem_compB' hM hr1_211 (by have := hv.1.1; omega) huy hvt2 hT
              rw [her, show (if r₁ = w then cw else if r₁ = v then cv else cT r₁) = cT r₁ from hT_cX r₁ hr1T1]
              exact (hr_v (hsym_vr1.mp her)).symm
          · simp only [cX, hne.symm, ↓reduceIte, hvt1, threadCompat]
            rw [show (if otherEnd G v v1 = w then cw else if otherEnd G v v1 = v then cv else cT (otherEnd G v v1)) =
              cT u3 from hT_cX u3 hu3_in1]
            exact fun h => hc3 h.symm
          · rw [hv0_eq, htvw0, otherEnd_of_tLen_zero G htvw0]
            simp only [cX, hne.symm, ↓reduceIte, threadCompat]; exact hadj.symm
        · rw [hT_cX u huT]
          rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t huT huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            simp only [X, Finset.mem_insert] at hend
            rcases hend with hw_e | hv_e | hT_e
            · simp only [cX, hw_e, ↓reduceIte]
              rcases otherDart_t1_eq_of_is110 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ huT)))
                  huy ht1 hw_e htwv0 hw_all with ho | ho
              · rw [show u = u1 from congrArg Prod.fst ho]; exact hc1
              · have hu_eq : u = otherEnd G w w2 := congrArg Prod.fst ho
                have hin : otherEnd G w w2 ∈ T₁ := hu_eq ▸ huT
                rw [hu_eq]; exact hw2_in hin
            · simp only [cX, hv_e, hne.symm, ↓reduceIte]
              have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ huT)))
                huy ht1 hv_e hv.1.2.2.1 hv1 hvt1
              rw [show u = u3 from congrArg Prod.fst ho]; exact hc3
            · rw [hT_cX _ hT_e]; exact hTint u huT y huy ht1 hT_e
          · subst u; subst y
            simp only [hy2r1_t, threadCompat]
            simp only [X, Finset.mem_insert] at hend
            rcases hend with hw_e | hv_e | hT_e
            · exact absurd hw_e (otherEnd_t2_ne_of_cnt0 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t (cnt2_eq_zero_of_is110 hM hw))
            · simp only [cX, hv_e, hne.symm, ↓reduceIte]; exact hr_v hv_e
            · exact absurd hT_e hy2r1_notT1
      · intro u hu y huy hout
        rw [← extF_eq hM hX f hu huy hout]
        simp only [X, Finset.mem_insert] at hu
        rcases hu with hu | hu | huT
        · subst u
          simp only [cX, ↓reduceIte]
          rcases hw_all y huy with hy | hy | hy <;> subst y
          · exfalso; apply hout; simp [X, T₁, hu1_in]
          · simp only [hwt2, threadCompat]; exact hw2_ext (fun hT => hout (by simp [X, hT]))
          · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htwv0]; simp [X]
        · subst u
          simp only [cX, hne.symm, ↓reduceIte]
          rcases hv_all y huy with hy | hy | hy <;> subst y
          · simp only [hvt2, threadCompat]; exact hv_ext hout
          · exfalso; apply hout; simp [X, T₁, hu3_in]
          · exfalso; apply hout; rw [hv0_eq, otherEnd_of_tLen_zero G htvw0]; simp [X]
        · rw [hT_cX u huT]
          rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t huT huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            have houtT : otherEnd G u y ∉ T₁ := fun h => hout (by simp [X, h])
            refine hText' u huT y huy ht1 houtT ?_ ?_ ?_
            · intro heq; apply hout
              have h1 : u = u1 := congrArg Prod.fst heq; have h2 : y = y1 := congrArg Prod.snd heq
              subst u; subst y; rw [hy1_end]; simp [X]
            · intro heq; apply hout
              have h1 : u = u3 := congrArg Prod.fst heq; have h2 : y = y3 := congrArg Prod.snd heq
              subst u; subst y; rw [hy3_end]; simp [X]
            · intro _ heq; apply hout
              have h1 : u = otherEnd G w w2 := congrArg Prod.fst heq
              have h2 : y = otherPrev G w w2 := congrArg Prod.snd heq
              subst u; subst y
              have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2
              rw [show otherEnd G (otherEnd G w w2) (otherPrev G w w2) = w from congrArg Prod.fst ho]
              simp [X]
          · subst u; subst y
            simp only [hy2r1_t, threadCompat]; exact hr_ext hout
    by_cases hw2T : otherEnd G w w2 ∈ T₁
    · -- Subcase 2A-2: ALL THREE exits (u1, y1), (u2, y2), (u3, y3) in T₁! Apply activeTree_three_exits!
      let u2 := otherEnd G w w2
      let y2 := otherPrev G w w2
      have hy2_adj : G.Adj u2 y2 := otherDart_adj G hw2
      have hy2_t1 : tLen G u2 y2 = 1 := by
        rw [tLen_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2, hwt2]
      have hy2_end : otherEnd G u2 y2 = w :=
        congrArg Prod.fst (otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2)
      have hne_12d : (u1, y1) ≠ (u2, y2) := fun heq => by
        have ho1 := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw1
        have ho2 := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2
        have h1 : u1 = u2 := congrArg Prod.fst heq; have h2 : y1 = y2 := congrArg Prod.snd heq
        have heq' : otherDart G u1 y1 = otherDart G u2 y2 := by rw [h1, h2]
        rw [ho1, ho2] at heq'
        exact hne12 (congrArg Prod.snd heq')
      have hne_23d : (u2, y2) ≠ (u3, y3) := fun heq => by
        have h1 : u2 = u3 := congrArg Prod.fst heq; have h2 : y2 = y3 := congrArg Prod.snd heq
        exact hne (hy2_end.symm.trans ((by rw [h1, h2] : otherEnd G u2 y2 = otherEnd G u3 y3).trans hy3_end))
      have hvalid_glue : ∀ (cr cw cv : Fin 5) (cT : V → Fin 5),
          cT r₁ = cr → (cycleGraph 5).Adj cw cv →
          (otherEnd G v v2 ∉ X → cv ≠ ef v v2) →
          (otherEnd G r₁ y2r1 ∉ X → cr ≠ ef r₁ y2r1) →
          (otherEnd G r₁ y2r1 = v → cr ≠ cv) →
          ValidThreeExitCol G T₁ (fun _ _ => False) u1 y1 u2 y2 u3 y3 ef cw cv cT → False := by
        intro cr cw cv cT hcr hadj hv_e hr_e hr_v ⟨hc1, hc2, hc3, hTint, hText'⟩
        exact hglue_same cw cv cT hadj hv_e (fun hout => hcr ▸ hr_e hout) (fun h => hcr ▸ hr_v h)
          hc1 hc3 (fun h => absurd hw2T h) (fun _ => hc2) hTint
          (fun u hu y huy ht1 hout h1 h3 h2 => hText' u hu y huy ht1 hout (fun h => h) h1 (h2 hw2T) h3)
      rcases activeTree_three_exits hM hr1_211 u1 y1 u2 y2 u3 y3
          hu1_in hy1_adj hy1_t1 (hy1_end.symm ▸ hw_notT1)
          hw2T hy2_adj hy2_t1 (hy2_end.symm ▸ hw_notT1)
          hu3_in1 hy3_adj hy3_t1 (hy3_end.symm ▸ hv_notT1)
          hne_12d hne_13d hne_23d ef with
        ⟨M0, M1, M2, Mv, hM0, hM1, hM2, hMv, hText⟩ |
        ⟨M0, Mw1, Mw2, Mv, hM0, hMw1, hMw2, hMv, hText⟩ |
        ⟨x_r, Mr, M0, M1, M2, Mv, hMr, hM0, hM1, hM2, hMv, hText⟩ |
        ⟨x_r, Mr, M0, Mw1, Mw2, Mv, hMr, hM0, hMw1, hMw2, hMv, hText⟩
      · -- Split at r₁, Topo 1!
        let L := if otherEnd G r₁ y2r1 = v then (Finset.univ : Finset (Fin 5)) else Finset.univ.erase (ef r₁ y2r1)
        have hL3 : 3 ≤ L.card := by
          dsimp only [L]; split_ifs
          · decide
          · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨a, haL, b, hbL, hab⟩ := exists_adj_pair_of_card_ge_three hL3
        let za := if otherEnd G r₁ y2r1 = v then a else ef v v2
        let zb := if otherEnd G r₁ y2r1 = v then b else ef v v2
        rcases strongPath_three_exits_topo1 hM0 hM1 hM2 hMv hab za zb with
          ⟨y, hyM0, cw, hcwI, cv, hcvM, hcvz, hadj⟩ | ⟨y, hyM0, cw, hcwI, cv, hcvM, hcvz, hadj⟩
        · obtain ⟨cT, hcr, hval⟩ := hText a y cw cv hyM0 hcwI hcvM
          refine hvalid_glue a cw cv cT hcr hadj ?_ ?_ ?_ hval
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
            simpa [za, hne'] using hcvz
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [h]; simp [X])
            simpa [L, hne'] using haL
          · intro h; exact (by simpa [za, h] using hcvz : cv ≠ a).symm
        · obtain ⟨cT, hcr, hval⟩ := hText b y cw cv hyM0 hcwI hcvM
          refine hvalid_glue b cw cv cT hcr hadj ?_ ?_ ?_ hval
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
            simpa [zb, hne'] using hcvz
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [h]; simp [X])
            simpa [L, hne'] using hbL
          · intro h; exact (by simpa [zb, h] using hcvz : cv ≠ b).symm
      · -- Split at r₁, Topo 2!
        let L := if otherEnd G r₁ y2r1 = v then (Finset.univ : Finset (Fin 5)) else Finset.univ.erase (ef r₁ y2r1)
        have hL3 : 3 ≤ L.card := by
          dsimp only [L]; split_ifs
          · decide
          · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨a, haL, b, hbL, hab⟩ := exists_adj_pair_of_card_ge_three hL3
        let za := if otherEnd G r₁ y2r1 = v then a else ef v v2
        let zb := if otherEnd G r₁ y2r1 = v then b else ef v v2
        have hz : za = zb ∨ (za = a ∧ zb = b) := by
          dsimp only [za, zb]; by_cases h : otherEnd G r₁ y2r1 = v <;> simp [h]
        rcases strongPath_three_exits_topo2 hM0 hMw1 hMw2 hMv hab za zb hz with
          ⟨y, hyM0, cw, hcwI, cv, hcvM, hcvz, hadj⟩ | ⟨y, hyM0, cw, hcwI, cv, hcvM, hcvz, hadj⟩
        · obtain ⟨cT, hcr, hval⟩ := hText a y cw cv hyM0 hcwI hcvM
          refine hvalid_glue a cw cv cT hcr hadj ?_ ?_ ?_ hval
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
            simpa [za, hne'] using hcvz
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [h]; simp [X])
            simpa [L, hne'] using haL
          · intro h; exact (by simpa [za, h] using hcvz : cv ≠ a).symm
        · obtain ⟨cT, hcr, hval⟩ := hText b y cw cv hyM0 hcwI hcvM
          refine hvalid_glue b cw cv cT hcr hadj ?_ ?_ ?_ hval
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
            simpa [zb, hne'] using hcvz
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [h]; simp [X])
            simpa [L, hne'] using hbL
          · intro h; exact (by simpa [zb, h] using hcvz : cv ≠ b).symm
      · -- Below r₁, Topo 1!
        have hLr_pos : 0 < ((nonAdjSet x_r).erase (ef r₁ y2r1)).card := by
          have ha := card_nonAdjSet x_r; have hb := card_erase_ge (A := nonAdjSet x_r) (ef r₁ y2r1); omega
        obtain ⟨cr, hcrE⟩ := Finset.card_pos.mp hLr_pos
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        obtain ⟨a, haM, b, hbM, hab⟩ := exists_adj_pair_of_card_ge_three (strongPath_card_ge_three hMr cr)
        let z := if otherEnd G r₁ y2r1 = v then cr else ef v v2
        rcases strongPath_three_exits_topo1 hM0 hM1 hM2 hMv hab z z with
          ⟨y, hyM0, cw, hcwI, cv, hcvM, hcvz, hadj⟩ | ⟨y, hyM0, cw, hcwI, cv, hcvM, hcvz, hadj⟩
        · obtain ⟨cT, hcr, hval⟩ := hText cr hcr_na a haM y hyM0 cw hcwI cv hcvM
          refine hvalid_glue cr cw cv cT hcr hadj ?_ (fun _ => hcr_ne) ?_ hval
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
            simpa [z, hne'] using hcvz
          · intro h; exact (by simpa [z, h] using hcvz : cv ≠ cr).symm
        · obtain ⟨cT, hcr, hval⟩ := hText cr hcr_na b hbM y hyM0 cw hcwI cv hcvM
          refine hvalid_glue cr cw cv cT hcr hadj ?_ (fun _ => hcr_ne) ?_ hval
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
            simpa [z, hne'] using hcvz
          · intro h; exact (by simpa [z, h] using hcvz : cv ≠ cr).symm
      · -- Below r₁, Topo 2!
        have hLr_pos : 0 < ((nonAdjSet x_r).erase (ef r₁ y2r1)).card := by
          have ha := card_nonAdjSet x_r; have hb := card_erase_ge (A := nonAdjSet x_r) (ef r₁ y2r1); omega
        obtain ⟨cr, hcrE⟩ := Finset.card_pos.mp hLr_pos
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        obtain ⟨a, haM, b, hbM, hab⟩ := exists_adj_pair_of_card_ge_three (strongPath_card_ge_three hMr cr)
        let z := if otherEnd G r₁ y2r1 = v then cr else ef v v2
        rcases strongPath_three_exits_topo2 hM0 hMw1 hMw2 hMv hab z z (Or.inl rfl) with
          ⟨y, hyM0, cw, hcwI, cv, hcvM, hcvz, hadj⟩ | ⟨y, hyM0, cw, hcwI, cv, hcvM, hcvz, hadj⟩
        · obtain ⟨cT, hcr, hval⟩ := hText cr hcr_na a haM y hyM0 cw hcwI cv hcvM
          refine hvalid_glue cr cw cv cT hcr hadj ?_ (fun _ => hcr_ne) ?_ hval
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
            simpa [z, hne'] using hcvz
          · intro h; exact (by simpa [z, h] using hcvz : cv ≠ cr).symm
        · obtain ⟨cT, hcr, hval⟩ := hText cr hcr_na b hbM y hyM0 cw hcwI cv hcvM
          refine hvalid_glue cr cw cv cT hcr hadj ?_ (fun _ => hcr_ne) ?_ hval
          · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
            simpa [z, hne'] using hcvz
          · intro h; exact (by simpa [z, h] using hcvz : cv ≠ cr).symm
    · -- Subcase 2A-1: w2 leaves T₁! Apply activeTree_two_exits at (u1, y1), (u3, y3)!
      rcases activeTree_two_exits hM hr1_211 u1 y1 u3 y3 hu1_in hy1_adj hy1_t1 (hy1_end.symm ▸ hw_notT1)
          hu3_in1 hy3_adj hy3_t1 (hy3_end.symm ▸ hv_notT1) hne_13d ef with
        ⟨Mw, Mv, hMw, hMv, hText⟩ | ⟨x₁, M0, Mw, Mv, hM0, hMw, hMv, hText⟩
      · by_cases hr1v : otherEnd G r₁ y2r1 = v
        · obtain ⟨cr, cw, hcwI, cv, hcvM, hcv_ne, hadj⟩ := strongPath_two_exits_self_zv hMw hMv (ef w w2)
          obtain ⟨hcwM, hcwNA⟩ := Finset.mem_inter.mp hcwI
          obtain ⟨cT, hcr, hc1, hc3, hTint, hText'⟩ := hText cr cw cv hcwM hcvM
          exact hglue_same cw cv cT hadj (fun hout => absurd (by rw [hsym_vr1.mpr hr1v]; simp [X, hr1T1]) hout)
            (fun hout => absurd (by rw [hr1v]; simp [X]) hout) (fun _ => hcr ▸ hcv_ne.symm)
            hc1 hc3 (fun _ h => (mem_nonAdjSet.mp hcwNA) h.symm) (fun h => absurd h hw2T) hTint
            (fun u hu y huy ht1 hout h1 h3 _ => hText' u hu y huy ht1 hout h1 h3)
        · have hA3 : 3 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef r₁ y2r1)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨cr, hcrE, cw, hcwI, cv, hcvM, hcv_ne, hadj⟩ :=
            strongPath_two_exits_triple hMw hMv (ef w w2) (ef v v2) hA3
          obtain ⟨hcwM, hcwNA⟩ := Finset.mem_inter.mp hcwI
          obtain ⟨cT, hcr, hc1, hc3, hTint, hText'⟩ := hText cr cw cv hcwM hcvM
          exact hglue_same cw cv cT hadj (fun _ => hcv_ne) (fun _ => hcr ▸ (Finset.mem_erase.mp hcrE).1)
            (fun h => absurd h hr1v) hc1 hc3 (fun _ h => (mem_nonAdjSet.mp hcwNA) h.symm)
            (fun h => absurd h hw2T) hTint (fun u hu y huy ht1 hout h1 h3 _ => hText' u hu y huy ht1 hout h1 h3)
      · have hLr_pos : 0 < ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
          have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
        obtain ⟨cr, hcrE⟩ := Finset.card_pos.mp hLr_pos
        obtain ⟨hcr_ne, hcr_na⟩ := Finset.mem_erase.mp hcrE
        let zv := if otherEnd G r₁ y2r1 = v then cr else ef v v2
        obtain ⟨x, hxM0, cw, hcwI, cv, hcvM, hcv_ne, hadj⟩ :=
          strongPath_two_exits_triple hMw hMv (ef w w2) zv (strongPath_card_ge_three hM0 cr)
        obtain ⟨hcwM, hcwNA⟩ := Finset.mem_inter.mp hcwI
        obtain ⟨cT, hcr, hc1, hc3, hTint, hText'⟩ := hText cr hcr_na x hxM0 cw hcwM cv hcvM
        refine hglue_same cw cv cT hadj ?_ (fun _ => hcr ▸ hcr_ne) ?_ hc1 hc3
          (fun _ h => (mem_nonAdjSet.mp hcwNA) h.symm) (fun h => absurd h hw2T) hTint
          (fun u hu y huy ht1 hout h1 h3 _ => hText' u hu y huy ht1 hout h1 h3)
        · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
          simpa [zv, hne'] using hcv_ne
        · intro h; rw [hcr]; exact (by simpa [zv, h] using hcv_ne : cv ≠ cr).symm
  · -- Case 2B: T₁ ≠ T₃ (Disjoint active trees)!
    have hdisj : Disjoint T₁ T₃ := compB_disjoint_of_ne hM hTeq
    have hr13_ne : r₁ ≠ r₃ := fun h => hTeq (by simp [T₁, T₃, h])
    let X : Finset V := insert w (insert v (T₁ ∪ T₃))
    have hX : X ⊆ V3 G := by
      intro x hx; simp only [X, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | rfl | hx1 | hx3
      · exact (mem_V3 G).mpr (by have := hw.1; omega)
      · exact (mem_V3 G).mpr (by have := hv.1.1; omega)
      · exact VB_subset_V3 G (compB_subset_VB G hM r₁ hx1)
      · exact VB_subset_V3 G (compB_subset_VB G hM r₃ hx3)
    obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨w, by simp [X]⟩
    let ef := extF hM hX f
    have hsym_vr1 : otherEnd G v v2 = r₁ ↔ otherEnd G r₁ y2r1 = v :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv.1.1; omega) hv2 hvt2 h hr1_211.2.1 hy2r1 hy2r1_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hv.1.2.1 hv2 hvt2).2⟩
    have hsym_vr3 : otherEnd G v v2 = r₃ ↔ otherEnd G r₃ y2r3 = v :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hv.1.1; omega) hv2 hvt2 h hr3_211.2.1 hy2r3 hy2r3_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr3_211.1; omega) hy2r3 hy2r3_t h hv.1.2.1 hv2 hvt2).2⟩
    have hsym_r1r3 : otherEnd G r₁ y2r1 = r₃ ↔ otherEnd G r₃ y2r3 = r₁ :=
      ⟨fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t h hr3_211.2.1 hy2r3 hy2r3_t).2,
       fun h => (otherEnd_t2_symm_of_cnt1 hM (by have := hr3_211.1; omega) hy2r3 hy2r3_t h hr1_211.2.1 hy2r1 hy2r1_t).2⟩
    -- Glue helper for T₁ ≠ T₃!
    have hglue_disj : ∀ (cw cv : Fin 5) (cT1 cT3 : V → Fin 5),
        (cycleGraph 5).Adj cw cv →
        (otherEnd G v v2 ∉ X → cv ≠ ef v v2) →
        (otherEnd G r₁ y2r1 ∉ X → cT1 r₁ ≠ ef r₁ y2r1) →
        (otherEnd G r₁ y2r1 = v → cT1 r₁ ≠ cv) →
        (otherEnd G r₁ y2r1 = r₃ → cT1 r₁ ≠ cT3 r₃) →
        (otherEnd G r₃ y2r3 ∉ X → cT3 r₃ ≠ ef r₃ y2r3) →
        (otherEnd G r₃ y2r3 = v → cT3 r₃ ≠ cv) →
        ¬ (cycleGraph 5).Adj (cT1 u1) cw → ¬ (cycleGraph 5).Adj (cT3 u3) cv →
        (otherEnd G w w2 ∉ T₁ → otherEnd G w w2 ∉ T₃ → ¬ (cycleGraph 5).Adj cw (ef w w2)) →
        (otherEnd G w w2 ∈ T₁ → ¬ (cycleGraph 5).Adj (cT1 (otherEnd G w w2)) cw) →
        (otherEnd G w w2 ∈ T₃ → ¬ (cycleGraph 5).Adj (cT3 (otherEnd G w w2)) cw) →
        (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∈ T₁ →
          ¬ (cycleGraph 5).Adj (cT1 u) (cT1 (otherEnd G u y))) →
        (∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₁ →
          (u, y) ≠ (u1, y1) →
          (otherEnd G w w2 ∈ T₁ → (u, y) ≠ (otherEnd G w w2, otherPrev G w w2)) →
          ¬ (cycleGraph 5).Adj (cT1 u) (ef u y)) →
        (∀ u ∈ T₃, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∈ T₃ →
          ¬ (cycleGraph 5).Adj (cT3 u) (cT3 (otherEnd G u y))) →
        (∀ u ∈ T₃, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₃ →
          (u, y) ≠ (u3, y3) →
          (otherEnd G w w2 ∈ T₃ → (u, y) ≠ (otherEnd G w w2, otherPrev G w w2)) →
          ¬ (cycleGraph 5).Adj (cT3 u) (ef u y)) →
        False := by
      intro cw cv cT1 cT3 hadj hv_e hr1_e hr1_v hr1_r3 hr3_e hr3_v hc1 hc3
        hw2_e hw2_1 hw2_3 hT1int hT1ext' hT3int hT3ext'
      let cX : V → Fin 5 := fun x =>
        if x = w then cw else if x = v then cv else if x ∈ T₁ then cT1 x else cT3 x
      have hT1_cX : ∀ u ∈ T₁, cX u = cT1 u := fun u hu => by
        have huw : u ≠ w := fun h => hw_notT1 (h ▸ hu)
        have huv : u ≠ v := fun h => hv_notT1 (h ▸ hu)
        simp only [cX, huw, huv, hu, ↓reduceIte]
      have hT3_cX : ∀ u ∈ T₃, cX u = cT3 u := fun u hu => by
        have huw : u ≠ w := fun h => hw_notT3 (h ▸ hu)
        have huv : u ≠ v := fun h => hv_notT3 (h ▸ hu)
        have hun1 : u ∉ T₁ := Finset.disjoint_right.mp hdisj hu
        simp only [cX, huw, huv, hun1, ↓reduceIte]
      have ht1_not_T3 : ∀ u ∈ T₁, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₃ := fun u hu y huy ht1 h3 => by
        have hadjB : (graphB G hM).Adj u (otherEnd G u y) :=
          (graphB_adj_iff hM).mpr ⟨compB_subset_VB G hM r₁ hu, compB_subset_VB G hM r₃ h3, y, huy, ht1, rfl⟩
        have hmem1 : otherEnd G u y ∈ T₁ := (mem_compB hM).mpr
          ⟨compB_subset_VB G hM r₃ h3, ((mem_compB hM).mp hu).2.trans hadjB.reachable⟩
        exact Finset.disjoint_left.mp hdisj hmem1 h3
      have ht3_not_T1 : ∀ u ∈ T₃, ∀ y, G.Adj u y → tLen G u y = 1 → otherEnd G u y ∉ T₁ := fun u hu y huy ht1 h1 => by
        have hadjB : (graphB G hM).Adj u (otherEnd G u y) :=
          (graphB_adj_iff hM).mpr ⟨compB_subset_VB G hM r₃ hu, compB_subset_VB G hM r₁ h1, y, huy, ht1, rfl⟩
        have hmem3 : otherEnd G u y ∈ T₃ := (mem_compB hM).mpr
          ⟨compB_subset_VB G hM r₁ h1, ((mem_compB hM).mp hu).2.trans hadjB.reachable⟩
        exact Finset.disjoint_left.mp hdisj h1 hmem3
      refine hM.no_extend_on_X hX f cX ?_ ?_
      · intro u hu y huy hend
        simp only [X, Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with hu | hu | hu1 | hu3
        · subst u
          rcases hw_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, ↓reduceIte, hwt1, threadCompat]
            rw [show (if otherEnd G w w1 = w then cw else if otherEnd G w w1 = v then cv else if otherEnd G w w1 ∈ T₁ then cT1 (otherEnd G w w1) else cT3 (otherEnd G w w1)) =
              cT1 u1 from hT1_cX u1 hu1_in]
            exact fun h => hc1 h.symm
          · simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with h | h | hT1 | hT3
            · exact absurd h hw2_new
            · exact absurd h hw2_nev
            · simp only [cX, ↓reduceIte, hwt2, threadCompat]
              rw [show (if otherEnd G w w2 = w then cw else if otherEnd G w w2 = v then cv else if otherEnd G w w2 ∈ T₁ then cT1 (otherEnd G w w2) else cT3 (otherEnd G w w2)) =
                cT1 (otherEnd G w w2) from hT1_cX _ hT1]
              exact fun h => hw2_1 hT1 h.symm
            · simp only [cX, ↓reduceIte, hwt2, threadCompat]
              rw [show (if otherEnd G w w2 = w then cw else if otherEnd G w w2 = v then cv else if otherEnd G w w2 ∈ T₁ then cT1 (otherEnd G w w2) else cT3 (otherEnd G w w2)) =
                cT3 (otherEnd G w w2) from hT3_cX _ hT3]
              exact fun h => hw2_3 hT3 h.symm
          · rw [htwv0, otherEnd_of_tLen_zero G htwv0]
            simp only [cX, ↓reduceIte, hne.symm, threadCompat]; exact hadj
        · subst u
          rcases hv_all y huy with hy | hy | hy <;> subst y
          · simp only [cX, hne.symm, ↓reduceIte, hvt2, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with h | h | hT1 | hT3
            · exact absurd h (otherEnd_t2_ne_of_cnt0 hM (by have := hv.1.1; omega) huy hvt2 (cnt2_eq_zero_of_is110 hM hw))
            · exact absurd h (hM.no_loop_thread (hX (by simp [X])) huy)
            · have her := otherEnd_t2_eq_root_of_mem_compB' hM hr1_211 (by have := hv.1.1; omega) huy hvt2 hT1
              rw [her, show (if r₁ = w then cw else if r₁ = v then cv else if r₁ ∈ T₁ then cT1 r₁ else cT3 r₁) = cT1 r₁ from hT1_cX r₁ hr1T1]
              exact (hr1_v (hsym_vr1.mp her)).symm
            · have her := otherEnd_t2_eq_root_of_mem_compB' hM hr3_211 (by have := hv.1.1; omega) huy hvt2 hT3
              rw [her, show (if r₃ = w then cw else if r₃ = v then cv else if r₃ ∈ T₁ then cT1 r₃ else cT3 r₃) = cT3 r₃ from hT3_cX r₃ hr3T3]
              exact (hr3_v (hsym_vr3.mp her)).symm
          · simp only [cX, hne.symm, ↓reduceIte, hvt1, threadCompat]
            rw [show (if otherEnd G v v1 = w then cw else if otherEnd G v v1 = v then cv else if otherEnd G v v1 ∈ T₁ then cT1 (otherEnd G v v1) else cT3 (otherEnd G v v1)) =
              cT3 u3 from hT3_cX u3 hu3_in]
            exact fun h => hc3 h.symm
          · rw [hv0_eq, htvw0, otherEnd_of_tLen_zero G htvw0]
            simp only [cX, hne.symm, ↓reduceIte, threadCompat]; exact hadj.symm
        · rw [hT1_cX u hu1]
          rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t hu1 huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with hw_e | hv_e | hT1_e | hT3_e
            · simp only [cX, hw_e, ↓reduceIte]
              rcases otherDart_t1_eq_of_is110 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ hu1)))
                  huy ht1 hw_e htwv0 hw_all with ho | ho
              · rw [show u = u1 from congrArg Prod.fst ho]; exact hc1
              · have hu_eq : u = otherEnd G w w2 := congrArg Prod.fst ho
                have hin : otherEnd G w w2 ∈ T₁ := hu_eq ▸ hu1
                rw [hu_eq]; exact hw2_1 hin
            · exfalso
              have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₁ hu1)))
                huy ht1 hv_e hv.1.2.2.1 hv1 hvt1
              have hu_eq : u = u3 := congrArg Prod.fst ho
              exact Finset.disjoint_left.mp hdisj hu1 (hu_eq ▸ hu3_in)
            · rw [hT1_cX _ hT1_e]; exact hT1int u hu1 y huy ht1 hT1_e
            · exact absurd hT3_e (ht1_not_T3 u hu1 y huy ht1)
          · subst u; subst y
            simp only [hy2r1_t, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with hw_e | hv_e | hT1_e | hT3_e
            · exact absurd hw_e (otherEnd_t2_ne_of_cnt0 hM (by have := hr1_211.1; omega) hy2r1 hy2r1_t (cnt2_eq_zero_of_is110 hM hw))
            · simp only [cX, hv_e, hne.symm, ↓reduceIte]; exact hr1_v hv_e
            · exact absurd hT1_e hy2r1_notT1
            · have her := otherEnd_t2_eq_root_of_mem_compB' hM hr3_211 (by have := hr1_211.1; omega) hy2r1 hy2r1_t hT3_e
              rw [her, hT3_cX r₃ hr3T3]; exact hr1_r3 her
        · rw [hT3_cX u hu3]
          rcases compB_dart_tLen hM hr3_211 hy2r3 hy2r3_t hu3 huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with hw_e | hv_e | hT1_e | hT3_e
            · simp only [cX, hw_e, ↓reduceIte]
              rcases otherDart_t1_eq_of_is110 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₃ hu3)))
                  huy ht1 hw_e htwv0 hw_all with ho | ho
              · exfalso
                have hu_eq : u = u1 := congrArg Prod.fst ho
                exact Finset.disjoint_right.mp hdisj hu3 (hu_eq ▸ hu1_in)
              · have hu_eq : u = otherEnd G w w2 := congrArg Prod.fst ho
                have hin : otherEnd G w w2 ∈ T₃ := hu_eq ▸ hu3
                rw [hu_eq]; exact hw2_3 hin
            · simp only [cX, hv_e, hne.symm, ↓reduceIte]
              have ho := otherDart_t1_eq_of_cnt1 hM ((mem_V3 G).mp (VB_subset_V3 G (compB_subset_VB G hM r₃ hu3)))
                huy ht1 hv_e hv.1.2.2.1 hv1 hvt1
              rw [show u = u3 from congrArg Prod.fst ho]; exact hc3
            · exact absurd hT1_e (ht3_not_T1 u hu3 y huy ht1)
            · rw [hT3_cX _ hT3_e]; exact hT3int u hu3 y huy ht1 hT3_e
          · subst u; subst y
            simp only [hy2r3_t, threadCompat]
            simp only [X, Finset.mem_insert, Finset.mem_union] at hend
            rcases hend with hw_e | hv_e | hT1_e | hT3_e
            · exact absurd hw_e (otherEnd_t2_ne_of_cnt0 hM (by have := hr3_211.1; omega) hy2r3 hy2r3_t (cnt2_eq_zero_of_is110 hM hw))
            · simp only [cX, hv_e, hne.symm, ↓reduceIte]; exact hr3_v hv_e
            · have her := otherEnd_t2_eq_root_of_mem_compB' hM hr1_211 (by have := hr3_211.1; omega) hy2r3 hy2r3_t hT1_e
              rw [her, hT1_cX r₁ hr1T1]; exact (hr1_r3 (hsym_r1r3.mpr her)).symm
            · exact absurd hT3_e hy2r3_notT3
      · intro u hu y huy hout
        rw [← extF_eq hM hX f hu huy hout]
        simp only [X, Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with hu | hu | hu1 | hu3
        · subst u
          simp only [cX, ↓reduceIte]
          rcases hw_all y huy with hy | hy | hy <;> subst y
          · exfalso; apply hout; simp [X, T₁, hu1_in]
          · simp only [hwt2, threadCompat]
            exact hw2_e (fun h => hout (by simp [X, h])) (fun h => hout (by simp [X, h]))
          · exfalso; apply hout; rw [otherEnd_of_tLen_zero G htwv0]; simp [X]
        · subst u
          simp only [cX, hne.symm, ↓reduceIte]
          rcases hv_all y huy with hy | hy | hy <;> subst y
          · simp only [hvt2, threadCompat]; exact hv_e hout
          · exfalso; apply hout; simp [X, T₃, hu3_in]
          · exfalso; apply hout; rw [hv0_eq, otherEnd_of_tLen_zero G htvw0]; simp [X]
        · rw [hT1_cX u hu1]
          rcases compB_dart_tLen hM hr1_211 hy2r1 hy2r1_t hu1 huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            have houtT : otherEnd G u y ∉ T₁ := fun h => hout (by simp [X, h])
            refine hT1ext' u hu1 y huy ht1 houtT ?_ ?_
            · intro heq; apply hout
              have h1 : u = u1 := congrArg Prod.fst heq; have h2 : y = y1 := congrArg Prod.snd heq
              subst u; subst y; rw [hy1_end]; simp [X]
            · intro _ heq; apply hout
              have h1 : u = otherEnd G w w2 := congrArg Prod.fst heq
              have h2 : y = otherPrev G w w2 := congrArg Prod.snd heq
              subst u; subst y
              have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2
              rw [show otherEnd G (otherEnd G w w2) (otherPrev G w w2) = w from congrArg Prod.fst ho]
              simp [X]
          · subst u; subst y
            simp only [hy2r1_t, threadCompat]; exact hr1_e hout
        · rw [hT3_cX u hu3]
          rcases compB_dart_tLen hM hr3_211 hy2r3 hy2r3_t hu3 huy with ht1 | ⟨hur, hyr⟩
          · simp only [ht1, threadCompat]
            have houtT : otherEnd G u y ∉ T₃ := fun h => hout (by simp [X, h])
            refine hT3ext' u hu3 y huy ht1 houtT ?_ ?_
            · intro heq; apply hout
              have h1 : u = u3 := congrArg Prod.fst heq; have h2 : y = y3 := congrArg Prod.snd heq
              subst u; subst y; rw [hy3_end]; simp [X]
            · intro _ heq; apply hout
              have h1 : u = otherEnd G w w2 := congrArg Prod.fst heq
              have h2 : y = otherPrev G w w2 := congrArg Prod.snd heq
              subst u; subst y
              have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2
              rw [show otherEnd G (otherEnd G w w2) (otherPrev G w w2) = w from congrArg Prod.fst ho]
              simp [X]
          · subst u; subst y
            simp only [hy2r3_t, threadCompat]; exact hr3_e hout
    -- Split on where w2 ends: in T₁, in T₃, or outside T₁ ∪ T₃!
    by_cases hw2T1 : otherEnd G w w2 ∈ T₁
    · -- Subcase 2B-2: w2 ∈ T₁! activeTree_two_exits on T₁ + activeTree_one_exit on T₃!
      have hw2_notT3 : otherEnd G w w2 ∉ T₃ := Finset.disjoint_left.mp hdisj hw2T1
      let u2 := otherEnd G w w2
      let y2 := otherPrev G w w2
      have hy2_adj : G.Adj u2 y2 := otherDart_adj G hw2
      have hy2_t1 : tLen G u2 y2 = 1 := by
        rw [tLen_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2, hwt2]
      have hy2_end : otherEnd G u2 y2 = w :=
        congrArg Prod.fst (otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2)
      have hne_12d : (u1, y1) ≠ (u2, y2) := fun heq => by
        have ho1 := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw1
        have ho2 := otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2
        have h1 : u1 = u2 := congrArg Prod.fst heq; have h2 : y1 = y2 := congrArg Prod.snd heq
        have heq' : otherDart G u1 y1 = otherDart G u2 y2 := by rw [h1, h2]
        rw [ho1, ho2] at heq'; exact hne12 (congrArg Prod.snd heq')
      obtain ⟨x₃, M₃, hM₃, hT3ext⟩ :=
        activeTree_one_exit hM hr3_211 u3 y3 hu3_in hy3_adj hy3_t1 (hy3_end.symm ▸ hv_notT3) ef
      rcases activeTree_two_exits hM hr1_211 u1 y1 u2 y2 hu1_in hy1_adj hy1_t1 (hy1_end.symm ▸ hw_notT1)
          hw2T1 hy2_adj hy2_t1 (hy2_end.symm ▸ hw_notT1) hne_12d ef with
        ⟨M1, M2, hM1, hM2, hT1ext⟩ | ⟨x₁, M0, M1, M2, hM0, hM1, hM2, hT1ext⟩
      · -- Split at r₁!
        by_cases hr1v : otherEnd G r₁ y2r1 = v
        · have hL3 : 2 ≤ ((nonAdjSet x₃).erase (ef r₃ y2r3)).card := by
            have ha := card_nonAdjSet x₃; have hb := card_erase_ge (A := nonAdjSet x₃) (ef r₃ y2r3); omega
          obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four (strongPath_union_ge_four hM₃ hL3)
          obtain ⟨cw, hcwI⟩ := Finset.card_pos.mp (by have := strongPath_inter_nonempty hM1 hM2 z; omega : 0 < (M1 z ∩ M2 z).card)
          obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
          have hrem : 1 ≤ ((adjSet cw).erase z).card := by
            have ha := card_adjSet cw; have hb := card_erase_ge (A := adjSet cw) z; omega
          obtain ⟨cv, hcvE⟩ := Finset.card_pos.mp hrem
          obtain ⟨hcv_nez, hcv_adj⟩ := Finset.mem_erase.mp hcvE
          obtain ⟨cr3, hcr3E, hcvM3⟩ := Finset.mem_biUnion.mp (hz cv hcv_nez)
          obtain ⟨hcr3_ne, hcr3_na⟩ := Finset.mem_erase.mp hcr3E
          obtain ⟨cT1, hcr1, hc1, hc2, hT1i, hT1e⟩ := hT1ext z cw cw hcw1 hcw2
          obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
          exact hglue_disj cw cv cT1 cT3 (mem_adjSet.mp hcv_adj)
            (fun hout => absurd (by rw [hsym_vr1.mpr hr1v]; simp [X, hr1T1]) hout)
            (fun hout => absurd (by rw [hr1v]; simp [X]) hout) (fun _ => hcr1 ▸ hcv_nez.symm)
            (fun h => absurd (hr1v.symm.trans h) hv_ner3) (fun _ => hcr3 ▸ hcr3_ne)
            (fun h => absurd ((hsym_vr1.mpr hr1v).symm.trans (hsym_vr3.mpr h)) hr13_ne)
            hc1 hc3 (fun h _ => absurd hw2T1 h) (fun _ => hc2) (fun h => absurd h hw2_notT3)
            hT1i (fun u hu y huy ht1 hout h1 h2 => hT1e u hu y huy ht1 hout h1 (h2 hw2T1))
            hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
        · by_cases hr1r3 : otherEnd G r₁ y2r1 = r₃
          · obtain ⟨cr3, hcr3_na⟩ := Finset.card_pos.mp (by rw [card_nonAdjSet]; omega : 0 < (nonAdjSet x₃).card)
            let Sv := (M₃ cr3).erase (ef v v2)
            have hSv2 : 2 ≤ Sv.card := by
              dsimp only [Sv]; have ha := strongPath_card_ge_three hM₃ cr3; have hb := card_erase_ge (A := M₃ cr3) (ef v v2); omega
            let A := (Finset.univ : Finset (Fin 5)).erase cr3
            have hA4 : 4 ≤ A.card := by
              dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            let Sw := A.biUnion (fun cr1 => M1 cr1 ∩ M2 cr1)
            have hSw3 : 3 ≤ Sw.card := strongPath_inter_biUnion_ge_three hM1 hM2 hA4
            obtain ⟨cw, hcwU, cv, hcvE, hadj⟩ := exists_adj_between
              (by have := card_adj_image_ge_four hSw3; omega : 6 ≤ (adjImage Sw).card + Sv.card)
            obtain ⟨cr1, hcr1E, hcwI⟩ := Finset.mem_biUnion.mp hcwU
            obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
            obtain ⟨hcv_ne, hcvM3⟩ := Finset.mem_erase.mp hcvE
            obtain ⟨cT1, hcr1, hc1, hc2, hT1i, hT1e⟩ := hT1ext cr1 cw cw hcw1 hcw2
            obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
            exact hglue_disj cw cv cT1 cT3 hadj (fun _ => hcv_ne)
              (fun hout => absurd (by rw [hr1r3]; simp [X, hr3T3]) hout) (fun h => absurd h hr1v)
              (fun _ => hcr1 ▸ hcr3 ▸ (Finset.mem_erase.mp hcr1E).1)
              (fun hout => absurd (by rw [hsym_r1r3.mp hr1r3]; simp [X, hr1T1]) hout)
              (fun h => absurd ((hsym_r1r3.mp hr1r3).symm.trans h) hv_ner1.symm)
              hc1 hc3 (fun h _ => absurd hw2T1 h) (fun _ => hc2) (fun h => absurd h hw2_notT3)
              hT1i (fun u hu y huy ht1 hout h1 h2 => hT1e u hu y huy ht1 hout h1 (h2 hw2T1))
              hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
          · -- r₁ ext! |Sw| ≥ 3 -> |adjImage Sw| ≥ 4! T₃ gives |Sv| ≥ 3!
            let A := (Finset.univ : Finset (Fin 5)).erase (ef r₁ y2r1)
            have hA4 : 4 ≤ A.card := by
              dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            let Sw := A.biUnion (fun cr1 => M1 cr1 ∩ M2 cr1)
            have hSw3 : 3 ≤ Sw.card := strongPath_inter_biUnion_ge_three hM1 hM2 hA4
            by_cases hr3v : otherEnd G r₃ y2r3 = v
            · have hSv4 := strongPath_self_avoid_ge_four hM₃ (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₃).card)
              obtain ⟨cw, hcwU, cv, hcvS, hadj⟩ := exists_adj_between
                (by have := card_adj_image_ge_four hSw3; omega : 6 ≤ (adjImage Sw).card +
                  (Finset.univ.filter (fun cv : Fin 5 => ∃ cr3 ∈ nonAdjSet x₃, cr3 ≠ cv ∧ cv ∈ M₃ cr3)).card)
              obtain ⟨cr1, hcr1E, hcwI⟩ := Finset.mem_biUnion.mp hcwU
              obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
              obtain ⟨_, cr3, hcr3_na, hcr3_ne, hcvM3⟩ := Finset.mem_filter.mp hcvS
              obtain ⟨cT1, hcr1, hc1, hc2, hT1i, hT1e⟩ := hT1ext cr1 cw cw hcw1 hcw2
              obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
              exact hglue_disj cw cv cT1 cT3 hadj
                (fun hout => absurd (by rw [hsym_vr3.mpr hr3v]; simp [X, hr3T3]) hout)
                (fun _ => hcr1 ▸ (Finset.mem_erase.mp hcr1E).1) (fun h => absurd h hr1v) (fun h => absurd h hr1r3)
                (fun hout => absurd (by rw [hr3v]; simp [X]) hout) (fun _ => hcr3 ▸ hcr3_ne)
                hc1 hc3 (fun h _ => absurd hw2T1 h) (fun _ => hc2) (fun h => absurd h hw2_notT3)
                hT1i (fun u hu y huy ht1 hout h1 h2 => hT1e u hu y huy ht1 hout h1 (h2 hw2T1))
                hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
            · have hL3 : 2 ≤ ((nonAdjSet x₃).erase (ef r₃ y2r3)).card := by
                have ha := card_nonAdjSet x₃; have hb := card_erase_ge (A := nonAdjSet x₃) (ef r₃ y2r3); omega
              let Sv := (((nonAdjSet x₃).erase (ef r₃ y2r3)).biUnion M₃).erase (ef v v2)
              have hSv3 : 3 ≤ Sv.card := by
                dsimp only [Sv]; have ha := strongPath_union_ge_four hM₃ hL3
                have hb := card_erase_ge (A := ((nonAdjSet x₃).erase (ef r₃ y2r3)).biUnion M₃) (ef v v2); omega
              obtain ⟨cw, hcwU, cv, hcvE, hadj⟩ := exists_adj_between
                (by have := card_adj_image_ge_four hSw3; omega : 6 ≤ (adjImage Sw).card + Sv.card)
              obtain ⟨cr1, hcr1E, hcwI⟩ := Finset.mem_biUnion.mp hcwU
              obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
              obtain ⟨hcv_ne, hcvU⟩ := Finset.mem_erase.mp hcvE
              obtain ⟨cr3, hcr3E, hcvM3⟩ := Finset.mem_biUnion.mp hcvU
              obtain ⟨hcr3_ne, hcr3_na⟩ := Finset.mem_erase.mp hcr3E
              obtain ⟨cT1, hcr1, hc1, hc2, hT1i, hT1e⟩ := hT1ext cr1 cw cw hcw1 hcw2
              obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
              exact hglue_disj cw cv cT1 cT3 hadj (fun _ => hcv_ne)
                (fun _ => hcr1 ▸ (Finset.mem_erase.mp hcr1E).1) (fun h => absurd h hr1v) (fun h => absurd h hr1r3)
                (fun _ => hcr3 ▸ hcr3_ne) (fun h => absurd h hr3v)
                hc1 hc3 (fun h _ => absurd hw2T1 h) (fun _ => hc2) (fun h => absurd h hw2_notT3)
                hT1i (fun u hu y huy ht1 hout h1 h2 => hT1e u hu y huy ht1 hout h1 (h2 hw2T1))
                hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
      · -- Split below r₁!
        by_cases hr1v : otherEnd G r₁ y2r1 = v
        · have hL3 : 2 ≤ ((nonAdjSet x₃).erase (ef r₃ y2r3)).card := by
            have ha := card_nonAdjSet x₃; have hb := card_erase_ge (A := nonAdjSet x₃) (ef r₃ y2r3); omega
          obtain ⟨z, hz⟩ := exists_missing_of_card_ge_four (strongPath_union_ge_four hM₃ hL3)
          obtain ⟨cr1, hcr1_na, hcr1_ok⟩ := exists_cr_not_dist2 x₁ z
          obtain ⟨x, hxM0⟩ := Finset.card_pos.mp (by have := strongPath_card_ge_three hM0 cr1; omega : 0 < (M0 cr1).card)
          obtain ⟨cw, hcwI⟩ := Finset.card_pos.mp (by have := strongPath_inter_nonempty hM1 hM2 x; omega : 0 < (M1 x ∩ M2 x).card)
          obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
          obtain ⟨cv, hadj, hcv_ne1, hcv_nez⟩ := hcr1_ok cw
          obtain ⟨cr3, hcr3E, hcvM3⟩ := Finset.mem_biUnion.mp (hz cv hcv_nez)
          obtain ⟨hcr3_ne, hcr3_na⟩ := Finset.mem_erase.mp hcr3E
          obtain ⟨cT1, hcr1, hc1, hc2, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na x hxM0 cw hcw1 cw hcw2
          obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
          exact hglue_disj cw cv cT1 cT3 hadj
            (fun hout => absurd (by rw [hsym_vr1.mpr hr1v]; simp [X, hr1T1]) hout)
            (fun hout => absurd (by rw [hr1v]; simp [X]) hout) (fun _ => hcr1 ▸ hcv_ne1.symm)
            (fun h => absurd (hr1v.symm.trans h) hv_ner3) (fun _ => hcr3 ▸ hcr3_ne)
            (fun h => absurd ((hsym_vr1.mpr hr1v).symm.trans (hsym_vr3.mpr h)) hr13_ne)
            hc1 hc3 (fun h _ => absurd hw2T1 h) (fun _ => hc2) (fun h => absurd h hw2_notT3)
            hT1i (fun u hu y huy ht1 hout h1 h2 => hT1e u hu y huy ht1 hout h1 (h2 hw2T1))
            hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
        · by_cases hr1r3 : otherEnd G r₁ y2r1 = r₃
          · obtain ⟨cr3, hcr3_na⟩ := Finset.card_pos.mp (by rw [card_nonAdjSet]; omega : 0 < (nonAdjSet x₃).card)
            let Sv := (M₃ cr3).erase (ef v v2)
            have hSv2 : 2 ≤ Sv.card := by
              dsimp only [Sv]; have ha := strongPath_card_ge_three hM₃ cr3; have hb := card_erase_ge (A := M₃ cr3) (ef v v2); omega
            have hL1 : 2 ≤ ((nonAdjSet x₁).erase cr3).card := by
              have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) cr3; omega
            let A := ((nonAdjSet x₁).erase cr3).biUnion M0
            let Sw := A.biUnion (fun x => M1 x ∩ M2 x)
            have hSw3 : 3 ≤ Sw.card := strongPath_inter_biUnion_ge_three hM1 hM2 (strongPath_union_ge_four hM0 hL1)
            obtain ⟨cw, hcwU, cv, hcvE, hadj⟩ := exists_adj_between
              (by have := card_adj_image_ge_four hSw3; omega : 6 ≤ (adjImage Sw).card + Sv.card)
            obtain ⟨x, hxA, hcwI⟩ := Finset.mem_biUnion.mp hcwU
            obtain ⟨cr1, hcr1E, hxM0⟩ := Finset.mem_biUnion.mp hxA
            obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
            obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
            obtain ⟨hcv_ne, hcvM3⟩ := Finset.mem_erase.mp hcvE
            obtain ⟨cT1, hcr1, hc1, hc2, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na x hxM0 cw hcw1 cw hcw2
            obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
            exact hglue_disj cw cv cT1 cT3 hadj (fun _ => hcv_ne)
              (fun hout => absurd (by rw [hr1r3]; simp [X, hr3T3]) hout) (fun h => absurd h hr1v)
              (fun _ => hcr1 ▸ hcr3 ▸ hcr1_ne)
              (fun hout => absurd (by rw [hsym_r1r3.mp hr1r3]; simp [X, hr1T1]) hout)
              (fun h => absurd ((hsym_r1r3.mp hr1r3).symm.trans h) hv_ner1.symm)
              hc1 hc3 (fun h _ => absurd hw2T1 h) (fun _ => hc2) (fun h => absurd h hw2_notT3)
              hT1i (fun u hu y huy ht1 hout h1 h2 => hT1e u hu y huy ht1 hout h1 (h2 hw2T1))
              hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
          · have hL1 : 2 ≤ ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
              have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
            let A := ((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M0
            let Sw := A.biUnion (fun x => M1 x ∩ M2 x)
            have hSw3 : 3 ≤ Sw.card := strongPath_inter_biUnion_ge_three hM1 hM2 (strongPath_union_ge_four hM0 hL1)
            by_cases hr3v : otherEnd G r₃ y2r3 = v
            · have hSv4 := strongPath_self_avoid_ge_four hM₃ (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₃).card)
              obtain ⟨cw, hcwU, cv, hcvS, hadj⟩ := exists_adj_between
                (by have := card_adj_image_ge_four hSw3; omega : 6 ≤ (adjImage Sw).card +
                  (Finset.univ.filter (fun cv : Fin 5 => ∃ cr3 ∈ nonAdjSet x₃, cr3 ≠ cv ∧ cv ∈ M₃ cr3)).card)
              obtain ⟨x, hxA, hcwI⟩ := Finset.mem_biUnion.mp hcwU
              obtain ⟨cr1, hcr1E, hxM0⟩ := Finset.mem_biUnion.mp hxA
              obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
              obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
              obtain ⟨_, cr3, hcr3_na, hcr3_ne, hcvM3⟩ := Finset.mem_filter.mp hcvS
              obtain ⟨cT1, hcr1, hc1, hc2, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na x hxM0 cw hcw1 cw hcw2
              obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
              exact hglue_disj cw cv cT1 cT3 hadj
                (fun hout => absurd (by rw [hsym_vr3.mpr hr3v]; simp [X, hr3T3]) hout)
                (fun _ => hcr1 ▸ hcr1_ne) (fun h => absurd h hr1v) (fun h => absurd h hr1r3)
                (fun hout => absurd (by rw [hr3v]; simp [X]) hout) (fun _ => hcr3 ▸ hcr3_ne)
                hc1 hc3 (fun h _ => absurd hw2T1 h) (fun _ => hc2) (fun h => absurd h hw2_notT3)
                hT1i (fun u hu y huy ht1 hout h1 h2 => hT1e u hu y huy ht1 hout h1 (h2 hw2T1))
                hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
            · have hL3 : 2 ≤ ((nonAdjSet x₃).erase (ef r₃ y2r3)).card := by
                have ha := card_nonAdjSet x₃; have hb := card_erase_ge (A := nonAdjSet x₃) (ef r₃ y2r3); omega
              let Sv := (((nonAdjSet x₃).erase (ef r₃ y2r3)).biUnion M₃).erase (ef v v2)
              have hSv3 : 3 ≤ Sv.card := by
                dsimp only [Sv]; have ha := strongPath_union_ge_four hM₃ hL3
                have hb := card_erase_ge (A := ((nonAdjSet x₃).erase (ef r₃ y2r3)).biUnion M₃) (ef v v2); omega
              obtain ⟨cw, hcwU, cv, hcvE, hadj⟩ := exists_adj_between
                (by have := card_adj_image_ge_four hSw3; omega : 6 ≤ (adjImage Sw).card + Sv.card)
              obtain ⟨x, hxA, hcwI⟩ := Finset.mem_biUnion.mp hcwU
              obtain ⟨cr1, hcr1E, hxM0⟩ := Finset.mem_biUnion.mp hxA
              obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
              obtain ⟨hcw1, hcw2⟩ := Finset.mem_inter.mp hcwI
              obtain ⟨hcv_ne, hcvU⟩ := Finset.mem_erase.mp hcvE
              obtain ⟨cr3, hcr3E, hcvM3⟩ := Finset.mem_biUnion.mp hcvU
              obtain ⟨hcr3_ne, hcr3_na⟩ := Finset.mem_erase.mp hcr3E
              obtain ⟨cT1, hcr1, hc1, hc2, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na x hxM0 cw hcw1 cw hcw2
              obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
              exact hglue_disj cw cv cT1 cT3 hadj (fun _ => hcv_ne)
                (fun _ => hcr1 ▸ hcr1_ne) (fun h => absurd h hr1v) (fun h => absurd h hr1r3)
                (fun _ => hcr3 ▸ hcr3_ne) (fun h => absurd h hr3v)
                hc1 hc3 (fun h _ => absurd hw2T1 h) (fun _ => hc2) (fun h => absurd h hw2_notT3)
                hT1i (fun u hu y huy ht1 hout h1 h2 => hT1e u hu y huy ht1 hout h1 (h2 hw2T1))
                hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
    · by_cases hw2T3 : otherEnd G w w2 ∈ T₃
      · -- Subcase 2B-3: w2 ∈ T₃! activeTree_one_exit on T₁ + activeTree_two_exits on T₃!
        let u2 := otherEnd G w w2
        let y2 := otherPrev G w w2
        have hy2_adj : G.Adj u2 y2 := otherDart_adj G hw2
        have hy2_t1 : tLen G u2 y2 = 1 := by
          rw [tLen_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2, hwt2]
        have hy2_end : otherEnd G u2 y2 = w :=
          congrArg Prod.fst (otherDart_otherDart G hM.minDeg_ge_two (by have := hw.1; omega) hw2)
        have hne_23d : (u2, y2) ≠ (u3, y3) := fun heq => by
          have h1 : u2 = u3 := congrArg Prod.fst heq; have h2 : y2 = y3 := congrArg Prod.snd heq
          exact hne (hy2_end.symm.trans ((by rw [h1, h2] : otherEnd G u2 y2 = otherEnd G u3 y3).trans hy3_end))
        obtain ⟨x₁, M₁, hM₁, hT1ext⟩ :=
          activeTree_one_exit hM hr1_211 u1 y1 hu1_in hy1_adj hy1_t1 (hy1_end.symm ▸ hw_notT1) ef
        rcases activeTree_two_exits hM hr3_211 u2 y2 u3 y3 hw2T3 hy2_adj hy2_t1 (hy2_end.symm ▸ hw_notT3)
            hu3_in hy3_adj hy3_t1 (hy3_end.symm ▸ hv_notT3) hne_23d ef with
          ⟨Mw, Mv, hMw, hMv, hT3ext⟩ | ⟨x₃, M0, Mw, Mv, hM0, hMw, hMv, hT3ext⟩
        · -- Split at r₃!
          by_cases hr1_in : otherEnd G r₁ y2r1 = r₃ ∨ otherEnd G r₁ y2r1 = v
          · obtain ⟨cr1, hcr1_na⟩ := Finset.card_pos.mp (by rw [card_nonAdjSet]; omega : 0 < (nonAdjSet x₁).card)
            let fr3 := if otherEnd G r₁ y2r1 = r₃ then cr1 else ef r₃ y2r3
            let zv := if otherEnd G r₁ y2r1 = v then cr1 else ef v v2
            have hA3 : 3 ≤ ((Finset.univ : Finset (Fin 5)).erase fr3).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
            obtain ⟨cr3, hcr3E, cw, hcwI, cv, hcvM, hcvz, hadj⟩ :=
              strongPath_two_exits_strongRow hMw hMv (hM₁.1 cr1) zv hA3
            obtain ⟨hcwMw, hcwM1⟩ := Finset.mem_inter.mp hcwI
            have hcr3_ne := (Finset.mem_erase.mp hcr3E).1
            obtain ⟨cT1, hcr1, hc1, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na cw hcwM1
            obtain ⟨cT3, hcr3, hc2, hc3, hT3i, hT3e⟩ := hT3ext cr3 cw cv hcwMw hcvM
            refine hglue_disj cw cv cT1 cT3 hadj ?_ ?_ ?_ ?_ ?_ ?_ hc1 hc3
              (fun _ h => absurd hw2T3 h) (fun h => absurd h hw2T1) (fun _ => hc2)
              hT1i (fun u hu y huy ht1 hout h1 _ => hT1e u hu y huy ht1 hout h1)
              hT3i (fun u hu y huy ht1 hout h3 h2 => hT3e u hu y huy ht1 hout (h2 hw2T3) h3)
            · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
              simpa [zv, hne'] using hcvz
            · intro hout; rcases hr1_in with h | h
              · exact absurd (by rw [h]; simp [X, hr3T3]) hout
              · exact absurd (by rw [h]; simp [X]) hout
            · intro h; rw [hcr1]; exact (by simpa [zv, h] using hcvz : cv ≠ cr1).symm
            · intro h; rw [hcr1, hcr3]; exact (by simpa [fr3, h] using hcr3_ne : cr3 ≠ cr1).symm
            · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ r₃ := fun h => hout (by rw [hsym_r1r3.mp h]; simp [X, hr1T1])
              rw [hcr3]; simpa [fr3, hne'] using hcr3_ne
            · intro h; rcases hr1_in with h1 | h1
              · exact absurd ((hsym_r1r3.mp h1).symm.trans h) hv_ner1.symm
              · exact absurd ((hsym_vr1.mpr h1).symm.trans (hsym_vr3.mpr h)) hr13_ne
          · push Not at hr1_in
            have hL1 : 2 ≤ ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
              have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
            obtain ⟨z₁, hz₁⟩ := exists_missing_of_card_ge_four (strongPath_union_ge_four hM₁ hL1)
            by_cases hr3v : otherEnd G r₃ y2r3 = v
            · obtain ⟨cr3, cw, hcwI, cv, hcvM, hcv_ne, hadj⟩ := strongPath_two_exits_self_zv hMw hMv (z₁ + 1)
              obtain ⟨hcwMw, hcwNA⟩ := Finset.mem_inter.mp hcwI
              have hcw_nez : cw ≠ z₁ := fun h => by
                rw [h, mem_nonAdjSet] at hcwNA
                exact hcwNA ((by decide : ∀ a : Fin 5, (cycleGraph 5).Adj (a + 1) a) z₁)
              obtain ⟨cr1, hcr1E, hcwM1⟩ := Finset.mem_biUnion.mp (hz₁ cw hcw_nez)
              obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
              obtain ⟨cT1, hcr1, hc1, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na cw hcwM1
              obtain ⟨cT3, hcr3, hc2, hc3, hT3i, hT3e⟩ := hT3ext cr3 cw cv hcwMw hcvM
              exact hglue_disj cw cv cT1 cT3 hadj
                (fun hout => absurd (by rw [hsym_vr3.mpr hr3v]; simp [X, hr3T3]) hout)
                (fun _ => hcr1 ▸ hcr1_ne) (fun h => absurd h hr1_in.2) (fun h => absurd h hr1_in.1)
                (fun hout => absurd (by rw [hr3v]; simp [X]) hout) (fun _ => hcr3 ▸ hcv_ne.symm)
                hc1 hc3 (fun _ h => absurd hw2T3 h) (fun h => absurd h hw2T1) (fun _ => hc2)
                hT1i (fun u hu y huy ht1 hout h1 _ => hT1e u hu y huy ht1 hout h1)
                hT3i (fun u hu y huy ht1 hout h3 h2 => hT3e u hu y huy ht1 hout (h2 hw2T3) h3)
            · have hA3 : 3 ≤ ((Finset.univ : Finset (Fin 5)).erase (ef r₃ y2r3)).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
              obtain ⟨cr3, hcr3E, cw, hcwMw, hcw_nez, cv, hcvM, hcv_ne, hadj⟩ :=
                strongPath_two_exits_erase_triple hMw hMv z₁ (ef v v2) hA3
              obtain ⟨cr1, hcr1E, hcwM1⟩ := Finset.mem_biUnion.mp (hz₁ cw hcw_nez)
              obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
              obtain ⟨cT1, hcr1, hc1, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na cw hcwM1
              obtain ⟨cT3, hcr3, hc2, hc3, hT3i, hT3e⟩ := hT3ext cr3 cw cv hcwMw hcvM
              exact hglue_disj cw cv cT1 cT3 hadj (fun _ => hcv_ne)
                (fun _ => hcr1 ▸ hcr1_ne) (fun h => absurd h hr1_in.2) (fun h => absurd h hr1_in.1)
                (fun _ => hcr3 ▸ (Finset.mem_erase.mp hcr3E).1) (fun h => absurd h hr3v)
                hc1 hc3 (fun _ h => absurd hw2T3 h) (fun h => absurd h hw2T1) (fun _ => hc2)
                hT1i (fun u hu y huy ht1 hout h1 _ => hT1e u hu y huy ht1 hout h1)
                hT3i (fun u hu y huy ht1 hout h3 h2 => hT3e u hu y huy ht1 hout (h2 hw2T3) h3)
        · -- Split below r₃!
          by_cases hr1_in : otherEnd G r₁ y2r1 = r₃ ∨ otherEnd G r₁ y2r1 = v
          · obtain ⟨cr1, hcr1_na⟩ := Finset.card_pos.mp (by rw [card_nonAdjSet]; omega : 0 < (nonAdjSet x₁).card)
            let fr3 := if otherEnd G r₁ y2r1 = r₃ then cr1 else ef r₃ y2r3
            let zv := if otherEnd G r₁ y2r1 = v then cr1 else ef v v2
            have hL3_pos : 0 < ((nonAdjSet x₃).erase fr3).card := by
              have ha := card_nonAdjSet x₃; have hb := card_erase_ge (A := nonAdjSet x₃) fr3; omega
            obtain ⟨cr3, hcr3E⟩ := Finset.card_pos.mp hL3_pos
            obtain ⟨hcr3_ne, hcr3_na⟩ := Finset.mem_erase.mp hcr3E
            obtain ⟨x, hxM0, cw, hcwI, cv, hcvM, hcvz, hadj⟩ :=
              strongPath_two_exits_strongRow hMw hMv (hM₁.1 cr1) zv (strongPath_card_ge_three hM0 cr3)
            obtain ⟨hcwMw, hcwM1⟩ := Finset.mem_inter.mp hcwI
            obtain ⟨cT1, hcr1, hc1, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na cw hcwM1
            obtain ⟨cT3, hcr3, hc2, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na x hxM0 cw hcwMw cv hcvM
            refine hglue_disj cw cv cT1 cT3 hadj ?_ ?_ ?_ ?_ ?_ ?_ hc1 hc3
              (fun _ h => absurd hw2T3 h) (fun h => absurd h hw2T1) (fun _ => hc2)
              hT1i (fun u hu y huy ht1 hout h1 _ => hT1e u hu y huy ht1 hout h1)
              hT3i (fun u hu y huy ht1 hout h3 h2 => hT3e u hu y huy ht1 hout (h2 hw2T3) h3)
            · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ v := fun h => hout (by rw [hsym_vr1.mpr h]; simp [X, hr1T1])
              simpa [zv, hne'] using hcvz
            · intro hout; rcases hr1_in with h | h
              · exact absurd (by rw [h]; simp [X, hr3T3]) hout
              · exact absurd (by rw [h]; simp [X]) hout
            · intro h; rw [hcr1]; exact (by simpa [zv, h] using hcvz : cv ≠ cr1).symm
            · intro h; rw [hcr1, hcr3]; exact (by simpa [fr3, h] using hcr3_ne : cr3 ≠ cr1).symm
            · intro hout; have hne' : otherEnd G r₁ y2r1 ≠ r₃ := fun h => hout (by rw [hsym_r1r3.mp h]; simp [X, hr1T1])
              rw [hcr3]; simpa [fr3, hne'] using hcr3_ne
            · intro h; rcases hr1_in with h1 | h1
              · exact absurd ((hsym_r1r3.mp h1).symm.trans h) hv_ner1.symm
              · exact absurd ((hsym_vr1.mpr h1).symm.trans (hsym_vr3.mpr h)) hr13_ne
          · push Not at hr1_in
            have hL1 : 2 ≤ ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
              have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
            obtain ⟨z₁, hz₁⟩ := exists_missing_of_card_ge_four (strongPath_union_ge_four hM₁ hL1)
            have hL3_pos : 0 < ((nonAdjSet x₃).erase (ef r₃ y2r3)).card := by
              have ha := card_nonAdjSet x₃; have hb := card_erase_ge (A := nonAdjSet x₃) (ef r₃ y2r3); omega
            obtain ⟨cr3, hcr3E⟩ := Finset.card_pos.mp hL3_pos
            obtain ⟨hcr3_ne, hcr3_na⟩ := Finset.mem_erase.mp hcr3E
            let zv := if otherEnd G r₃ y2r3 = v then cr3 else ef v v2
            obtain ⟨x, hxM0, cw, hcwMw, hcw_nez, cv, hcvM, hcvz, hadj⟩ :=
              strongPath_two_exits_erase_triple hMw hMv z₁ zv (strongPath_card_ge_three hM0 cr3)
            obtain ⟨cr1, hcr1E, hcwM1⟩ := Finset.mem_biUnion.mp (hz₁ cw hcw_nez)
            obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
            obtain ⟨cT1, hcr1, hc1, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na cw hcwM1
            obtain ⟨cT3, hcr3, hc2, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na x hxM0 cw hcwMw cv hcvM
            refine hglue_disj cw cv cT1 cT3 hadj ?_ (fun _ => hcr1 ▸ hcr1_ne)
              (fun h => absurd h hr1_in.2) (fun h => absurd h hr1_in.1) (fun _ => hcr3 ▸ hcr3_ne) ?_
              hc1 hc3 (fun _ h => absurd hw2T3 h) (fun h => absurd h hw2T1) (fun _ => hc2)
              hT1i (fun u hu y huy ht1 hout h1 _ => hT1e u hu y huy ht1 hout h1)
              hT3i (fun u hu y huy ht1 hout h3 h2 => hT3e u hu y huy ht1 hout (h2 hw2T3) h3)
            · intro hout; have hne' : otherEnd G r₃ y2r3 ≠ v := fun h => hout (by rw [hsym_vr3.mpr h]; simp [X, hr3T3])
              simpa [zv, hne'] using hcvz
            · intro h; rw [hcr3]; exact (by simpa [zv, h] using hcvz : cv ≠ cr3).symm
      · -- Subcase 2B-1: w2 ∉ T₁ ∧ w2 ∉ T₃! activeTree_one_exit on BOTH T₁ and T₃!
        obtain ⟨x₁, M₁, hM₁, hT1ext⟩ :=
          activeTree_one_exit hM hr1_211 u1 y1 hu1_in hy1_adj hy1_t1 (hy1_end.symm ▸ hw_notT1) ef
        obtain ⟨x₃, M₃, hM₃, hT3ext⟩ :=
          activeTree_one_exit hM hr3_211 u3 y3 hu3_in hy3_adj hy3_t1 (hy3_end.symm ▸ hv_notT3) ef
        by_cases hr1r3 : otherEnd G r₁ y2r1 = r₃
        · obtain ⟨a, ha1, b, hb1, hab⟩ :=
            exists_adj_pair_of_card_ge_three (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₁).card)
          have hne_ab : a ≠ b := (cycleGraph 5).ne_of_adj hab
          have hrem : 1 ≤ ((nonAdjSet x₃) \ {a, b}).card := by
            have h1 := Finset.card_sdiff_add_card_inter (nonAdjSet x₃) {a, b}
            have h2 : (nonAdjSet x₃ ∩ {a, b}).card ≤ 2 :=
              le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [Finset.card_pair hne_ab])
            have h3 := card_nonAdjSet x₃; omega
          obtain ⟨cr3, hcr3S⟩ := Finset.card_pos.mp hrem
          obtain ⟨hcr3_na, hcr3_notab⟩ := Finset.mem_sdiff.mp hcr3S
          have hne_a3 : a ≠ cr3 := fun h => hcr3_notab (by simp [h])
          have hne_b3 : b ≠ cr3 := fun h => hcr3_notab (by simp [h])
          let Sv := (M₃ cr3).erase (ef v v2)
          have hSv2 : 2 ≤ Sv.card := by
            dsimp only [Sv]; have ha := strongPath_card_ge_three hM₃ cr3; have hb := card_erase_ge (A := M₃ cr3) (ef v v2); omega
          obtain ⟨cw, hcwNA, cv, hcvE, hadj⟩ := exists_adj_between
            (by have := card_adj_image_ge_four (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet (ef w w2)).card); omega :
              6 ≤ (adjImage (nonAdjSet (ef w w2))).card + Sv.card)
          obtain ⟨hcv_ne, hcvM3⟩ := Finset.mem_erase.mp hcvE
          have hcw_in : cw ∈ M₁ a ∪ M₁ b := by rw [hM₁.2.2 a b hab]; exact Finset.mem_univ cw
          obtain ⟨cr1, hcr1_na, hcr1_ne3, hcwM1⟩ : ∃ cr1 ∈ nonAdjSet x₁, cr1 ≠ cr3 ∧ cw ∈ M₁ cr1 := by
            rcases Finset.mem_union.mp hcw_in with h | h
            · exact ⟨a, ha1, hne_a3, h⟩
            · exact ⟨b, hb1, hne_b3, h⟩
          obtain ⟨cT1, hcr1, hc1, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na cw hcwM1
          obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
          exact hglue_disj cw cv cT1 cT3 hadj (fun _ => hcv_ne)
            (fun hout => absurd (by rw [hr1r3]; simp [X, hr3T3]) hout)
            (fun h => absurd (hr1r3.symm.trans h) hv_ner3.symm)
            (fun _ => hcr1 ▸ hcr3 ▸ hcr1_ne3)
            (fun hout => absurd (by rw [hsym_r1r3.mp hr1r3]; simp [X, hr1T1]) hout)
            (fun h => absurd ((hsym_r1r3.mp hr1r3).symm.trans h) hv_ner1.symm)
            hc1 hc3 (fun _ _ h => (mem_nonAdjSet.mp hcwNA) h.symm)
            (fun h => absurd h hw2T1) (fun h => absurd h hw2T3)
            hT1i (fun u hu y huy ht1 hout h1 _ => hT1e u hu y huy ht1 hout h1)
            hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
        · by_cases hr1v : otherEnd G r₁ y2r1 = v
          · have hL3 : 2 ≤ ((nonAdjSet x₃).erase (ef r₃ y2r3)).card := by
              have ha := card_nonAdjSet x₃; have hb := card_erase_ge (A := nonAdjSet x₃) (ef r₃ y2r3); omega
            let Sv := ((nonAdjSet x₃).erase (ef r₃ y2r3)).biUnion M₃
            obtain ⟨cr1, hcr1_na, cw, hcwI, cv, hcvU, hcv_ne1, hadj⟩ :=
              strongPath_adj_avoiding_root hM₁ (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₁).card)
                (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet (ef w w2)).card) (strongPath_union_ge_four hM₃ hL3)
            obtain ⟨hcwM1, hcwNA⟩ := Finset.mem_inter.mp hcwI
            obtain ⟨cr3, hcr3E, hcvM3⟩ := Finset.mem_biUnion.mp hcvU
            obtain ⟨hcr3_ne, hcr3_na⟩ := Finset.mem_erase.mp hcr3E
            obtain ⟨cT1, hcr1, hc1, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na cw hcwM1
            obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
            exact hglue_disj cw cv cT1 cT3 hadj
              (fun hout => absurd (by rw [hsym_vr1.mpr hr1v]; simp [X, hr1T1]) hout)
              (fun hout => absurd (by rw [hr1v]; simp [X]) hout) (fun _ => hcr1 ▸ hcv_ne1.symm)
              (fun h => absurd h hr1r3) (fun _ => hcr3 ▸ hcr3_ne)
              (fun h => absurd ((hsym_vr1.mpr hr1v).symm.trans (hsym_vr3.mpr h)) hr13_ne)
              hc1 hc3 (fun _ _ h => (mem_nonAdjSet.mp hcwNA) h.symm)
              (fun h => absurd h hw2T1) (fun h => absurd h hw2T3)
              hT1i (fun u hu y huy ht1 hout h1 _ => hT1e u hu y huy ht1 hout h1)
              hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
          · -- Neither r₁-(2)-r₃ nor r₁-(2)-v! Sw has size ≥ 2 -> adjImage ≥ 3; T₃ gives |Sv| ≥ 3!
            have hL1 : 2 ≤ ((nonAdjSet x₁).erase (ef r₁ y2r1)).card := by
              have ha := card_nonAdjSet x₁; have hb := card_erase_ge (A := nonAdjSet x₁) (ef r₁ y2r1); omega
            let Sw := (((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M₁) ∩ nonAdjSet (ef w w2)
            have hSw2 : 2 ≤ Sw.card := by
              dsimp only [Sw]
              have ha := strongPath_union_ge_four hM₁ hL1
              have hb := card_nonAdjSet (ef w w2)
              have hc := card_inter_ge (A := ((nonAdjSet x₁).erase (ef r₁ y2r1)).biUnion M₁) (B := nonAdjSet (ef w w2))
              omega
            by_cases hr3v : otherEnd G r₃ y2r3 = v
            · have hSv4 := strongPath_self_avoid_ge_four hM₃ (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet x₃).card)
              obtain ⟨cw, hcwI, cv, hcvS, hadj⟩ := exists_adj_between
                (by have := card_adj_image_ge_three hSw2; omega : 6 ≤ (adjImage Sw).card +
                  (Finset.univ.filter (fun cv : Fin 5 => ∃ cr3 ∈ nonAdjSet x₃, cr3 ≠ cv ∧ cv ∈ M₃ cr3)).card)
              obtain ⟨hcwU, hcwNA⟩ := Finset.mem_inter.mp hcwI
              obtain ⟨cr1, hcr1E, hcwM1⟩ := Finset.mem_biUnion.mp hcwU
              obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
              obtain ⟨_, cr3, hcr3_na, hcr3_ne, hcvM3⟩ := Finset.mem_filter.mp hcvS
              obtain ⟨cT1, hcr1, hc1, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na cw hcwM1
              obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
              exact hglue_disj cw cv cT1 cT3 hadj
                (fun hout => absurd (by rw [hsym_vr3.mpr hr3v]; simp [X, hr3T3]) hout)
                (fun _ => hcr1 ▸ hcr1_ne) (fun h => absurd h hr1v) (fun h => absurd h hr1r3)
                (fun hout => absurd (by rw [hr3v]; simp [X]) hout) (fun _ => hcr3 ▸ hcr3_ne)
                hc1 hc3 (fun _ _ h => (mem_nonAdjSet.mp hcwNA) h.symm)
                (fun h => absurd h hw2T1) (fun h => absurd h hw2T3)
                hT1i (fun u hu y huy ht1 hout h1 _ => hT1e u hu y huy ht1 hout h1)
                hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)
            · have hL3 : 2 ≤ ((nonAdjSet x₃).erase (ef r₃ y2r3)).card := by
                have ha := card_nonAdjSet x₃; have hb := card_erase_ge (A := nonAdjSet x₃) (ef r₃ y2r3); omega
              let Sv := (((nonAdjSet x₃).erase (ef r₃ y2r3)).biUnion M₃).erase (ef v v2)
              have hSv3 : 3 ≤ Sv.card := by
                dsimp only [Sv]; have ha := strongPath_union_ge_four hM₃ hL3
                have hb := card_erase_ge (A := ((nonAdjSet x₃).erase (ef r₃ y2r3)).biUnion M₃) (ef v v2); omega
              obtain ⟨cw, hcwI, cv, hcvE, hadj⟩ := exists_adj_between
                (by have := card_adj_image_ge_three hSw2; omega : 6 ≤ (adjImage Sw).card + Sv.card)
              obtain ⟨hcwU, hcwNA⟩ := Finset.mem_inter.mp hcwI
              obtain ⟨cr1, hcr1E, hcwM1⟩ := Finset.mem_biUnion.mp hcwU
              obtain ⟨hcr1_ne, hcr1_na⟩ := Finset.mem_erase.mp hcr1E
              obtain ⟨hcv_ne, hcvU⟩ := Finset.mem_erase.mp hcvE
              obtain ⟨cr3, hcr3E, hcvM3⟩ := Finset.mem_biUnion.mp hcvU
              obtain ⟨hcr3_ne, hcr3_na⟩ := Finset.mem_erase.mp hcr3E
              obtain ⟨cT1, hcr1, hc1, hT1i, hT1e⟩ := hT1ext cr1 hcr1_na cw hcwM1
              obtain ⟨cT3, hcr3, hc3, hT3i, hT3e⟩ := hT3ext cr3 hcr3_na cv hcvM3
              exact hglue_disj cw cv cT1 cT3 hadj (fun _ => hcv_ne)
                (fun _ => hcr1 ▸ hcr1_ne) (fun h => absurd h hr1v) (fun h => absurd h hr1r3)
                (fun _ => hcr3 ▸ hcr3_ne) (fun h => absurd h hr3v)
                hc1 hc3 (fun _ _ h => (mem_nonAdjSet.mp hcwNA) h.symm)
                (fun h => absurd h hw2T1) (fun h => absurd h hw2T3)
                hT1i (fun u hu y huy ht1 hout h1 _ => hT1e u hu y huy ht1 hout h1)
                hT3i (fun u hu y huy ht1 hout h3 _ => hT3e u hu y huy ht1 hout h3)

/-- **Hub Reduction H5:** No `(1, 1, 0)`-vertex `w` with a heavy `1`-thread is adjacent (`tLen = 0`)
to a `(2, 2, 0)`-vertex or a semi-bad `(2, 1, 0)`-vertex. -/
theorem no_H5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {w v : V}
    (hw : is110 G w) (hheavy : ∃ y, isHeavyDart G hM w y)
    (hv : is220 G v ∨ isSemiBad210 G hM v) (hwv : G.Adj w v) : False := by
  rcases hv with h | h
  · exact no_H5_220 hM hw hheavy h hwv
  · exact no_H5_sb hM hw hheavy h hwv

end PentagonThreeCycle
