module

public import PentagonThreeCycle.HomC5H3
public import PentagonThreeCycle.HomC5H5

/-!
# Borodin–Hartke–Ivanova–Kostochka–West Theorem: $\mathrm{mad}(G) < 12/5 \implies G \to C_5$

Completes the global discharging proof (in integer tenths, target `24`) showing that no minimal
triangle-free counterexample `MinC5 G` can satisfy `5 * G.edgeFinset.card < 6 * Fintype.card V`,
and deduces by strong induction that every finite triangle-free graph with maximum average degree
strictly less than $12/5$ admits a homomorphism to $C_5$.
-/

@[expose] public section

open SimpleGraph
open scoped Classical

namespace PentagonThreeCycle

/-! ### Part 1: Dart Payment Function and Conservation -/

/-- Payment (in integer tenths) charged to dart `(u, y)` leaving `u ∈ V3 G`.
- `2`-thread darts pay `4` (both endpoints pay `4`, sum `8 = 4 * 2`).
- `1`-thread darts pay `1` from an active Type-B tree exiting to a non-active vertex, `3` in the
  reverse direction, and `2` otherwise (sum `4 = 4 * 1`).
- `0`-thread darts pay `+2` to a `(2, 2, 0)`-neighbour (and `-2` from it), `+1` to a semi-bad
  `(2, 1, 0)`-neighbour (and `-1` from it), and `0` otherwise (sum `0 = 4 * 0` by H1, H2, H4). -/
noncomputable def dartPay {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) (u y : V) : ℤ :=
  if tLen G u y = 2 then 4
  else if tLen G u y = 1 then
    if isActiveB G hM u ∧ otherEnd G u y ∉ compB G hM u then 1
    else if ¬ isActiveB G hM u ∧ isActiveB G hM (otherEnd G u y) then 3
    else 2
  else
    if is220 G y then 2
    else if is220 G u then -2
    else if isSemiBad210 G hM y then 1
    else if isSemiBad210 G hM u then -1
    else 0

/-- Helper: `is220` and `isSemiBad210` are mutually exclusive. -/
lemma not_is220_and_isSemiBad210 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u : V}
    (h1 : is220 G u) (h2 : isSemiBad210 G hM u) : False := by
  have a := h1.2.1; have b := h2.1.2.1; omega

/-- Helper: if `isActiveB u` and `u -(1)- v` with `v ∈ VB G`, then `v ∈ compB u`. -/
lemma otherEnd_mem_compB_of_tLen_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y : V}
    (hu : u ∈ VB G) (huy : G.Adj u y) (ht1 : tLen G u y = 1)
    (hv : otherEnd G u y ∈ VB G) : otherEnd G u y ∈ compB G hM u := by
  have hadj : (graphB G hM).Adj u (otherEnd G u y) :=
    (graphB_adj_iff hM).mpr ⟨hu, hv, y, huy, ht1, rfl⟩
  exact (mem_compB hM).mpr ⟨hv, hadj.reachable⟩

/-- Opposite darts `(u, y)` and `otherDart G u y` always sum to `4 * tLen G u y`. -/
lemma dartPay_pair_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {u y : V} (hu : u ∈ V3 G) (huy : G.Adj u y) :
    dartPay G hM u y + dartPay G hM (otherEnd G u y) (otherPrev G u y) = 4 * (tLen G u y : ℤ) := by
  have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp hu
  have ht_rev : tLen G (otherEnd G u y) (otherPrev G u y) = tLen G u y :=
    tLen_otherDart G hM.minDeg_ge_two hu3 huy
  have ho := otherDart_otherDart G hM.minDeg_ge_two hu3 huy
  have hrev_end : otherEnd G (otherEnd G u y) (otherPrev G u y) = u := congrArg Prod.fst ho
  have hle2 := hM.tLen_le_two hu huy
  have hcases : tLen G u y = 2 ∨ tLen G u y = 1 ∨ tLen G u y = 0 := by omega
  rcases hcases with h2 | h1 | h0
  · simp [dartPay, ht_rev, h2]
  · simp only [dartPay, ht_rev, h1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hrev_end]
    by_cases hau : isActiveB G hM u
    · by_cases hin : otherEnd G u y ∈ compB G hM u
      · have hcomp : compB G hM (otherEnd G u y) = compB G hM u := compB_eq_of_mem hM hin
        have hav : isActiveB G hM (otherEnd G u y) := by
          obtain ⟨_, r, hr, hr211⟩ := hau
          exact ⟨compB_subset_VB G hM u hin, r, hcomp.symm ▸ hr, hr211⟩
        have hu_in_v : u ∈ compB G hM (otherEnd G u y) := hcomp.symm ▸ self_mem_compB hM hau.1
        simp [hau, hin, hav, hu_in_v]
      · have hnav : ¬ isActiveB G hM (otherEnd G u y) := fun hav =>
          hin (otherEnd_mem_compB_of_tLen_one hM hau.1 huy h1 hav.1)
        simp [hau, hin, hnav]
    · by_cases hav : isActiveB G hM (otherEnd G u y)
      · have hu_not_v : u ∉ compB G hM (otherEnd G u y) := fun hin => by
          obtain ⟨_, r, hr, hr211⟩ := hav
          exact hau ⟨compB_subset_VB G hM _ hin, r, (compB_eq_of_mem hM hin).symm ▸ hr, hr211⟩
        simp [hau, hav, hu_not_v]
      · simp [hau, hav]
  · have hend : otherEnd G u y = y := otherEnd_of_tLen_zero G h0
    have hprev : otherPrev G u y = u := by rw [otherPrev, h0, threadPair_zero]
    have htyu : tLen G y u = 0 := by rw [hend, hprev] at ht_rev; rw [ht_rev, h0]
    simp only [dartPay, hend, hprev, h0, htyu, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide,
      ↓reduceIte, Nat.cast_zero, mul_zero]
    by_cases hy220 : is220 G y
    · have hu_not220 : ¬ is220 G u := fun h => no_H1 hM h hy220 huy
      simp [hy220, hu_not220]
    · by_cases hu220 : is220 G u
      · simp [hy220, hu220]
      · by_cases hysb : isSemiBad210 G hM y
        · have hu_notsb : ¬ isSemiBad210 G hM u := fun h => no_H4 hM h.1 hysb huy
          simp [hy220, hu220, hysb, hu_notsb]
        · by_cases husb : isSemiBad210 G hM u
          · simp [hy220, hu220, hysb, husb]
          · simp [hy220, hu220, hysb, husb]

/-- Global payment conservation: the sum of `dartPay` over all darts leaving `V3 G` equals
`4 * (V2 G).card`. -/
lemma sum_dartPay_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) :
    ∑ u ∈ V3 G, ∑ y ∈ G.neighborFinset u, dartPay G hM u y = 4 * ((V2 G).card : ℤ) := by
  let D : Finset (V × V) := (V3 G).biUnion (fun u => (G.neighborFinset u).image (fun y => (u, y)))
  have hmem_D : ∀ d : V × V, d ∈ D ↔ d.1 ∈ V3 G ∧ G.Adj d.1 d.2 := fun ⟨u, y⟩ => by
    simp only [D, Finset.mem_biUnion, Finset.mem_image, G.mem_neighborFinset]
    constructor
    · rintro ⟨u', hu', y', hy', hEq⟩
      have h1 : u' = u := congrArg Prod.fst hEq; have h2 : y' = y := congrArg Prod.snd hEq
      subst h1; subst h2; exact ⟨hu', hy'⟩
    · rintro ⟨hu, huy⟩; exact ⟨u, hu, y, huy, rfl⟩
  have hsum_D : ∀ F : V → V → ℤ,
      ∑ d ∈ D, F d.1 d.2 = ∑ u ∈ V3 G, ∑ y ∈ G.neighborFinset u, F u y := fun F => by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_image]
      intro a _ b _ h; exact congrArg Prod.snd h
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
  let rev : V × V → V × V := fun d => otherDart G d.1 d.2
  have hrev_mem : ∀ d ∈ D, rev d ∈ D := fun d hd => by
    obtain ⟨hu, huy⟩ := (hmem_D d).mp hd
    exact (hmem_D (rev d)).mpr ⟨(mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp hu) huy).1,
      otherDart_adj G huy⟩
  have hrev_inv : ∀ d ∈ D, rev (rev d) = d := fun d hd => by
    obtain ⟨hu, huy⟩ := (hmem_D d).mp hd
    exact otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp hu) huy
  have hsum_rev : ∑ d ∈ D, dartPay G hM (rev d).1 (rev d).2 = ∑ d ∈ D, dartPay G hM d.1 d.2 := by
    refine Finset.sum_bij (fun d _ => rev d) hrev_mem ?_ ?_ (fun _ _ => rfl)
    · intro d1 hd1 d2 hd2 heq
      rw [← hrev_inv d1 hd1, heq, hrev_inv d2 hd2]
    · intro d hd
      exact ⟨rev d, hrev_mem d hd, hrev_inv d hd⟩
  have htwice : 2 * ∑ d ∈ D, dartPay G hM d.1 d.2 = 4 * ∑ d ∈ D, (tLen G d.1 d.2 : ℤ) := by
    calc 2 * ∑ d ∈ D, dartPay G hM d.1 d.2
        = (∑ d ∈ D, dartPay G hM d.1 d.2) + ∑ d ∈ D, dartPay G hM (rev d).1 (rev d).2 := by
          rw [hsum_rev, two_mul]
      _ = ∑ d ∈ D, (dartPay G hM d.1 d.2 + dartPay G hM (rev d).1 (rev d).2) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ d ∈ D, (4 * (tLen G d.1 d.2 : ℤ)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          obtain ⟨hu, huy⟩ := (hmem_D d).mp hd
          exact dartPay_pair_sum hM hu huy
      _ = 4 * ∑ d ∈ D, (tLen G d.1 d.2 : ℤ) := (Finset.mul_sum _ _ _).symm
  have htlen_nat : 2 * (V2 G).card = ∑ u ∈ V3 G, ∑ y ∈ G.neighborFinset u, tLen G u y :=
    two_mul_card_V2_eq_sum_tLen G hM.connected hM.minDeg_ge_two hM.V3_nonempty
  have htlen_int : ∑ d ∈ D, (tLen G d.1 d.2 : ℤ) = 2 * ((V2 G).card : ℤ) := by
    rw [hsum_D (fun u y => (tLen G u y : ℤ))]
    exact_mod_cast htlen_nat.symm
  rw [← hsum_D (dartPay G hM)]
  omega

/-! ### Part 2: Final Charge Bounds for Active Type-B Trees and Non-Active Vertices -/

/-- Final charge (in integer tenths) of a vertex `u ∈ V3 G`. -/
noncomputable def finalCharge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) (u : V) : ℤ :=
  10 * (G.degree u : ℤ) - ∑ y ∈ G.neighborFinset u, dartPay G hM u y

/-- **Active Type-B Tree Charge Bound:** Every active Type-B tree `T = compB G hM r` (`is211 G r`)
has total final charge `25 * T.card - 1 ≥ 24 * T.card`. -/
lemma activeB_finalCharge_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {r : V} (hr : is211 G r) :
    24 * ((compB G hM r).card : ℤ) ≤ ∑ u ∈ compB G hM r, finalCharge G hM u := by
  let T := compB G hM r
  have hrT : r ∈ T := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr))
  have hTVB : T ⊆ VB G := compB_subset_VB G hM r
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨r, hrT⟩
  obtain ⟨_, _, y2r, _, _, hy2r, _, _, hy2r_t, _, _, _, _⟩ := extract_211_darts hM hr
  -- Every vertex in T has degree 3!
  have hdeg3 : ∀ u ∈ T, G.degree u = 3 := fun u hu => by
    rcases (mem_VB G).mp (hTVB hu) with h | h <;> exact h.1
  -- For u ∈ T and y ∈ neighborFinset u, express dartPay u y via indicator of (tLen = 2) and (internal 1-thread)!
  have hpay_term : ∀ u ∈ T, ∀ y ∈ G.neighborFinset u,
      dartPay G hM u y =
        1 + (if tLen G u y = 2 then 3 else 0) +
          (if tLen G u y = 1 ∧ otherEnd G u y ∈ T then 1 else 0) := by
    intro u hu y hy
    have huy : G.Adj u y := (G.mem_neighborFinset u y).mp hy
    have hcomp : compB G hM u = T := compB_eq_of_mem hM hu
    have hact : isActiveB G hM u := ⟨hTVB hu, r, hcomp.symm ▸ hrT, hr⟩
    rcases compB_dart_tLen hM hr hy2r hy2r_t hu huy with ht1 | ⟨rfl, rfl⟩
    · simp only [dartPay, ht1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hact, hcomp, true_and]
      by_cases hin : otherEnd G u y ∈ T
      · simp [hin]
      · simp [hin]
    · simp [dartPay, hy2r_t]
  -- Sum dartPay over T!
  have hsum_pay_u : ∀ u ∈ T,
      ∑ y ∈ G.neighborFinset u, dartPay G hM u y =
        3 + 3 * (((G.neighborFinset u).filter (fun y => tLen G u y = 2)).card : ℤ) +
          (((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card : ℤ) := by
    intro u hu
    rw [Finset.sum_congr rfl (hpay_term u hu), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s0 : ∑ _y ∈ G.neighborFinset u, (1 : ℤ) = 3 := by
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg3 u hu]; norm_num
    have s1 : ∑ y ∈ G.neighborFinset u, (if tLen G u y = 2 then (3 : ℤ) else 0) =
        3 * (((G.neighborFinset u).filter (fun y => tLen G u y = 2)).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have s2 : ∑ y ∈ G.neighborFinset u, (if tLen G u y = 1 ∧ otherEnd G u y ∈ T then (1 : ℤ) else 0) =
        (((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card : ℤ) := by
      rw [Finset.sum_boole]
    rw [s0, s1, s2]
  have hcnt2_sum : ∑ u ∈ T, (((G.neighborFinset u).filter (fun y => tLen G u y = 2)).card : ℤ) = 1 := by
    rw [← Finset.add_sum_erase _ _ hrT]
    have hr_c2 : ((G.neighborFinset r).filter (fun y => tLen G r y = 2)).card = 1 := hr.2.1
    have her_c2 : ∀ u ∈ T.erase r, ((G.neighborFinset u).filter (fun y => tLen G u y = 2)).card = 0 := by
      intro u hu
      have h111 := activeB_erase_root_111 hM hr hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy ht2
      have h1 := tLen_eq_one_of_is111 hM h111 ((G.mem_neighborFinset u y).mp hy)
      omega
    rw [hr_c2, Finset.sum_eq_zero (fun u hu => by simp [her_c2 u hu]), add_zero]
    rfl
  have hint_nat : ∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card =
      2 * (T.card - 1) :=
    tree_internal_darts_eq hM T hTVB ⟨r, hrT⟩ (fun u hu v hv => compB_reachInB hM hu hv)
  have hint_int : ∑ u ∈ T, (((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card : ℤ) =
      2 * ((T.card : ℤ) - 1) := by
    have : (∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card : ℤ) =
        ((2 * (T.card - 1) : ℕ) : ℤ) := by exact_mod_cast hint_nat
    push_cast at this
    have hsub : ((T.card - 1 : ℕ) : ℤ) = (T.card : ℤ) - 1 := by omega
    rw [this, hsub]
  have hsum_deg : ∑ u ∈ T, (10 * (G.degree u : ℤ)) = 30 * (T.card : ℤ) := by
    have : ∑ u ∈ T, (10 * (G.degree u : ℤ)) = ∑ _u ∈ T, (30 : ℤ) :=
      Finset.sum_congr rfl fun u hu => by rw [hdeg3 u hu]; norm_num
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_pay : ∑ u ∈ T, ∑ y ∈ G.neighborFinset u, dartPay G hM u y = 5 * (T.card : ℤ) + 1 := by
    rw [Finset.sum_congr rfl hsum_pay_u, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcnt2_sum, hint_int, Finset.sum_const, nsmul_eq_mul]
    omega
  change 24 * (T.card : ℤ) ≤ ∑ u ∈ T, (10 * (G.degree u : ℤ) - ∑ y ∈ G.neighborFinset u, dartPay G hM u y)
  rw [Finset.sum_sub_distrib, hsum_deg, hsum_pay]
  omega

/-- Helper: every dart pays at most `4`. -/
lemma dartPay_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) (u y : V) :
    dartPay G hM u y ≤ 4 := by
  unfold dartPay; split_ifs <;> omega

/-- Helper: a `0`-thread dart pays at most `2`. -/
lemma dartPay_tLen0_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y : V} (h0 : tLen G u y = 0) :
    dartPay G hM u y ≤ 2 := by
  unfold dartPay; simp only [h0, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
  split_ifs <;> omega

/-- Helper: a `1`-thread dart from a non-active vertex pays at most `3`, and equals `2` if not heavy. -/
lemma dartPay_tLen1_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y : V} (h1 : tLen G u y = 1) :
    dartPay G hM u y ≤ 3 := by
  unfold dartPay; simp only [h1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; split_ifs <;> omega

lemma dartPay_tLen1_of_not_heavy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y : V}
    (hnotAct : ¬ isActiveB G hM u) (huy : G.Adj u y) (h1 : tLen G u y = 1)
    (hnotH : ¬ isHeavyDart G hM u y) : dartPay G hM u y = 2 := by
  have hna : ¬ isActiveB G hM (otherEnd G u y) := fun h => hnotH ⟨huy, h1, h⟩
  simp [dartPay, h1, hnotAct, hna]

/-- Helper: summing `f` over the 3 distinct neighbours of a degree-3 vertex. -/
lemma sum_neighborFinset_deg3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b c : V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hall : ∀ y, G.Adj u y → y = a ∨ y = b ∨ y = c) (f : V → ℤ) :
    ∑ y ∈ G.neighborFinset u, f y = f a + f b + f c := by
  have hset : G.neighborFinset u = {a, b, c} := by
    ext y; simp only [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hall y, by rintro (rfl | rfl | rfl) <;> assumption⟩
  rw [hset, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  omega

/-- **Non-Active Vertex Charge Bound:** Every vertex `u ∈ V3 G` with `¬ isActiveB G hM u` has
final charge at least `24`. -/
lemma nonActive_finalCharge_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {u : V} (hu : u ∈ V3 G) (hnotAct : ¬ isActiveB G hM u) :
    24 ≤ finalCharge G hM u := by
  have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp hu
  by_cases hdeg4 : 4 ≤ G.degree u
  · -- Degree ≥ 4: every dart pays ≤ 4, so 10 d - ∑ pay ≥ 6 d ≥ 24!
    have hsum_le : ∑ y ∈ G.neighborFinset u, dartPay G hM u y ≤ 4 * (G.degree u : ℤ) := by
      calc ∑ y ∈ G.neighborFinset u, dartPay G hM u y
          ≤ ∑ _y ∈ G.neighborFinset u, (4 : ℤ) := Finset.sum_le_sum fun y _ => dartPay_le_four hM u y
        _ = 4 * (G.degree u : ℤ) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
    unfold finalCharge; omega
  · have hdeg3 : G.degree u = 3 := by omega
    unfold finalCharge; rw [hdeg3]; norm_num
    -- Goal: ∑ y ∈ G.neighborFinset u, dartPay G hM u y ≤ 6!
    suffices ∑ y ∈ G.neighborFinset u, dartPay G hM u y ≤ 6 by omega
    rcases deg3_cases hM hdeg3 with h220 | h211 | h111 | h210 | h200 | h110 | h100 | h000
    · -- (2, 2, 0): 4 + 4 + (-2) = 6!
      obtain ⟨y2a, y2b, y0, hya, hyb, hy0, hta, htb, ht0, hab, ha0, hb0, hall⟩ := extract_220 hM h220
      rw [sum_neighborFinset_deg3 hya hyb hy0 hab ha0 hb0 hall]
      have hpa : dartPay G hM u y2a = 4 := by simp [dartPay, hta]
      have hpb : dartPay G hM u y2b = 4 := by simp [dartPay, htb]
      have hy0_not220 : ¬ is220 G y0 := fun h => no_H1 hM h220 h hy0
      have hp0 : dartPay G hM u y0 = -2 := by simp [dartPay, ht0, hy0_not220, h220]
      omega
    · -- (2, 1, 1): impossible since ¬ isActiveB!
      exact absurd ⟨(mem_VB G).mpr (Or.inl h211), u, self_mem_compB hM ((mem_VB G).mpr (Or.inl h211)), h211⟩ hnotAct
    · -- (1, 1, 1): ¬ isActiveB implies no dart is heavy, so each dart pays 2!
      have hle2 : ∀ y ∈ G.neighborFinset u, dartPay G hM u y ≤ 2 := fun y hy => by
        have huy : G.Adj u y := (G.mem_neighborFinset u y).mp hy
        have ht1 : tLen G u y = 1 := tLen_eq_one_of_is111 hM h111 huy
        have hnotH : ¬ isHeavyDart G hM u y := fun ⟨_, _, hact⟩ => by
          have huVB : u ∈ VB G := (mem_VB G).mpr (Or.inr h111)
          have hmem : otherEnd G u y ∈ compB G hM u := otherEnd_mem_compB_of_tLen_one hM huVB huy ht1 hact.1
          obtain ⟨_, r, hr, hr211⟩ := hact
          exact hnotAct ⟨huVB, r, (compB_eq_of_mem hM hmem) ▸ hr, hr211⟩
        rw [dartPay_tLen1_of_not_heavy hM hnotAct huy ht1 hnotH]
      calc ∑ y ∈ G.neighborFinset u, dartPay G hM u y
          ≤ ∑ _y ∈ G.neighborFinset u, (2 : ℤ) := Finset.sum_le_sum hle2
        _ = 6 := by rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg3]; norm_num
    · -- (2, 1, 0): split on semi-bad vs non-semi-bad!
      obtain ⟨y2, y1, y0, hy2, hy1, hy0, ht2, ht1, ht0, h21, h20, h10, hall⟩ := extract_210 hM h210
      rw [sum_neighborFinset_deg3 hy2 hy1 hy0 h21 h20 h10 hall]
      have hp2 : dartPay G hM u y2 = 4 := by simp [dartPay, ht2]
      have hu_not220 : ¬ is220 G u := fun h => by have a := h.2.1; have b := h210.2.1; omega
      have hy0_not220 : ¬ is220 G y0 := fun h => no_H2 hM h210 h hy0
      have hy0_notsb : ¬ isSemiBad210 G hM y0 := fun h => no_H4 hM h210 h hy0
      by_cases hsb : isSemiBad210 G hM u
      · have hp1 : dartPay G hM u y1 ≤ 3 := dartPay_tLen1_le_three hM ht1
        have hp0 : dartPay G hM u y0 = -1 := by simp [dartPay, ht0, hy0_not220, hu_not220, hy0_notsb, hsb]
        omega
      · have hnotH : ¬ isHeavyDart G hM u y1 := fun hh => hsb ⟨h210, y1, hh⟩
        have hp1 : dartPay G hM u y1 = 2 := dartPay_tLen1_of_not_heavy hM hnotAct hy1 ht1 hnotH
        have hp0 : dartPay G hM u y0 = 0 := by simp [dartPay, ht0, hy0_not220, hu_not220, hy0_notsb, hsb]
        omega
    · -- (2, 0, 0): 4 + at most one of y0a, y0b is (2,2,0) or semi-bad (by H3)!
      obtain ⟨y2, y0a, y0b, hy2, hya, hyb, ht2, hta, htb, hab, h2a, h2b, hall⟩ := extract_200 hM h200
      rw [sum_neighborFinset_deg3 hy2 hya hyb h2a h2b hab hall]
      have hp2 : dartPay G hM u y2 = 4 := by simp [dartPay, ht2]
      have hu_not220 : ¬ is220 G u := fun h => by have a := h.2.1; have b := h200.2.1; omega
      have hu_notsb : ¬ isSemiBad210 G hM u := fun h => by
        have := cnt1_eq_zero_of_is200 hM h200; have := h.1.2.2.1; omega
      have hpa_le : dartPay G hM u y0a ≤ 2 := dartPay_tLen0_le_two hM hta
      have hpb_le : dartPay G hM u y0b ≤ 2 := dartPay_tLen0_le_two hM htb
      by_cases ha : is220 G y0a ∨ isSemiBad210 G hM y0a
      · have hb : ¬ (is220 G y0b ∨ isSemiBad210 G hM y0b) := fun hb => no_H3 hM h200 ha hb hab hya hyb
        push Not at hb
        have hpb0 : dartPay G hM u y0b = 0 := by simp [dartPay, htb, hb.1, hb.2, hu_not220, hu_notsb]
        omega
      · push Not at ha
        have hpa0 : dartPay G hM u y0a = 0 := by simp [dartPay, hta, ha.1, ha.2, hu_not220, hu_notsb]
        omega
    · -- (1, 1, 0): if heavy then y0 pays 0 (by H5); if no heavy then 2 + 2 + ≤ 2 = 6!
      obtain ⟨y1a, y1b, y0, hya, hyb, hy0, hta, htb, ht0, hab, ha0, hb0, hall⟩ := extract_110 hM h110
      rw [sum_neighborFinset_deg3 hya hyb hy0 hab ha0 hb0 hall]
      have hu_not220 : ¬ is220 G u := fun h => by have := cnt2_eq_zero_of_is110 hM h110; have := h.2.1; omega
      have hu_notsb : ¬ isSemiBad210 G hM u := fun h => by have := cnt2_eq_zero_of_is110 hM h110; have := h.1.2.1; omega
      by_cases hh : ∃ y, isHeavyDart G hM u y
      · have hpa : dartPay G hM u y1a ≤ 3 := dartPay_tLen1_le_three hM hta
        have hpb : dartPay G hM u y1b ≤ 3 := dartPay_tLen1_le_three hM htb
        have hy0_n : ¬ (is220 G y0 ∨ isSemiBad210 G hM y0) := fun h => no_H5 hM h110 hh h hy0
        push Not at hy0_n
        have hp0 : dartPay G hM u y0 = 0 := by simp [dartPay, ht0, hy0_n.1, hy0_n.2, hu_not220, hu_notsb]
        omega
      · push Not at hh
        have hpa : dartPay G hM u y1a = 2 := dartPay_tLen1_of_not_heavy hM hnotAct hya hta (hh y1a)
        have hpb : dartPay G hM u y1b = 2 := dartPay_tLen1_of_not_heavy hM hnotAct hyb htb (hh y1b)
        have hp0 : dartPay G hM u y0 ≤ 2 := dartPay_tLen0_le_two hM ht0
        omega
    · -- (1, 0, 0): if heavy then not both y0a, y0b are (2,2,0) (by H6); else 2 + 2 + 2 = 6!
      obtain ⟨y1, y0a, y0b, hy1, hya, hyb, ht1, hta, htb, hab, h1a, h1b, hall⟩ := extract_100 hM h100
      rw [sum_neighborFinset_deg3 hy1 hya hyb h1a h1b hab hall]
      have hpa_le : dartPay G hM u y0a ≤ 2 := dartPay_tLen0_le_two hM hta
      have hpb_le : dartPay G hM u y0b ≤ 2 := dartPay_tLen0_le_two hM htb
      by_cases hh : ∃ y, isHeavyDart G hM u y
      · have hp1 : dartPay G hM u y1 ≤ 3 := dartPay_tLen1_le_three hM ht1
        by_cases ha : is220 G y0a
        · have hb : ¬ is220 G y0b := fun hb => no_H6 hM h100 hh ha hb hab hya hyb
          have hpb1 : dartPay G hM u y0b ≤ 1 := by
            unfold dartPay; simp only [htb, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, hb, ↓reduceIte]
            split_ifs <;> omega
          omega
        · have hpa1 : dartPay G hM u y0a ≤ 1 := by
            unfold dartPay; simp only [hta, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ha, ↓reduceIte]
            split_ifs <;> omega
          omega
      · push Not at hh
        have hp1 : dartPay G hM u y1 = 2 := dartPay_tLen1_of_not_heavy hM hnotAct hy1 ht1 (hh y1)
        omega
    · -- (0, 0, 0): every dart has tLen = 0, so each pays ≤ 2!
      have hle2 : ∀ y ∈ G.neighborFinset u, dartPay G hM u y ≤ 2 := fun y hy => by
        have huy : G.Adj u y := (G.mem_neighborFinset u y).mp hy
        have hsum := cntLen_sum_eq_deg hM hu
        have h0 : tLen G u y = 0 := by
          have hle := hM.tLen_le_two hu huy
          by_contra hne0
          have hc : tLen G u y = 1 ∨ tLen G u y = 2 := by omega
          rcases hc with h1 | h2
          · have hpos : 0 < cntLen G u 1 := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h1⟩⟩
            have := h000.1; have := h000.2; omega
          · have hpos : 0 < cntLen G u 2 := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h2⟩⟩
            have := h000.1; have := h000.2; omega
        exact dartPay_tLen0_le_two hM h0
      calc ∑ y ∈ G.neighborFinset u, dartPay G hM u y
          ≤ ∑ _y ∈ G.neighborFinset u, (2 : ℤ) := Finset.sum_le_sum hle2
        _ = 6 := by rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg3]; norm_num

/-! ### Part 3: Global Contradiction and Main Theorem -/

/-- No minimal triangle-free counterexample `MinC5 G` can satisfy `5 * |E(G)| < 6 * |V(G)|`. -/
theorem no_MinC5_of_mad_lt_twelve_fifths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    (hmad : 5 * G.edgeFinset.card < 6 * Fintype.card V) : False := by
  let A : Finset V := (V3 G).filter (isActiveB G hM)
  let B : Finset V := (V3 G).filter (fun u => ¬ isActiveB G hM u)
  let R : Finset V := (V3 G).filter (is211 G)
  have hAB_part : V3 G = A ∪ B := by
    ext u; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun u h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hA_biUnion : A = R.biUnion (compB G hM) := by
    ext u
    simp only [A, R, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, hact⟩
      obtain ⟨huVB, r, hr_mem, hr211⟩ := hact
      refine ⟨r, ⟨(mem_V3 G).mpr (by have := hr211.1; omega), hr211⟩, ?_⟩
      rw [compB_eq_of_mem hM hr_mem]
      exact self_mem_compB hM huVB
    · rintro ⟨r, ⟨_, hr211⟩, hu_mem⟩
      have huVB : u ∈ VB G := compB_subset_VB G hM r hu_mem
      refine ⟨VB_subset_V3 G huVB, huVB, r, ?_, hr211⟩
      rw [compB_eq_of_mem hM hu_mem]
      exact self_mem_compB hM ((mem_VB G).mpr (Or.inl hr211))
  have hR_disj : (R : Set V).PairwiseDisjoint (compB G hM) := by
    intro r₁ hr₁ r₂ hr₂ hne
    have h1 := (Finset.mem_filter.mp hr₁).2
    have h2 := (Finset.mem_filter.mp hr₂).2
    refine compB_disjoint_of_ne hM fun heq => ?_
    have hr2_in : r₂ ∈ compB G hM r₁ := heq.symm ▸ self_mem_compB hM ((mem_VB G).mpr (Or.inl h2))
    exact graphB_at_most_one_211 hM h1 h2 hne ((mem_compB hM).mp hr2_in).2
  have hsum_A : 24 * (A.card : ℤ) ≤ ∑ u ∈ A, finalCharge G hM u := by
    rw [hA_biUnion, Finset.card_biUnion hR_disj, Finset.sum_biUnion hR_disj, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => activeB_finalCharge_ge hM (Finset.mem_filter.mp hr).2
  have hsum_B : 24 * (B.card : ℤ) ≤ ∑ u ∈ B, finalCharge G hM u := by
    calc 24 * (B.card : ℤ) = ∑ _u ∈ B, (24 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ B, finalCharge G hM u := Finset.sum_le_sum fun u hu => by
          obtain ⟨hu3, hna⟩ := Finset.mem_filter.mp hu
          exact nonActive_finalCharge_ge hM hu3 hna
  have hsum_V3 : 24 * ((V3 G).card : ℤ) ≤ ∑ u ∈ V3 G, finalCharge G hM u := by
    rw [hAB_part, Finset.card_union_of_disjoint hAB_disj, Finset.sum_union hAB_disj, Nat.cast_add]
    omega
  have hfc_expand : ∑ u ∈ V3 G, finalCharge G hM u =
      10 * ∑ u ∈ V3 G, (G.degree u : ℤ) - 4 * ((V2 G).card : ℤ) := by
    unfold finalCharge
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_dartPay_eq hM]
  have hdeg_split : ∑ v : V, G.degree v = 2 * (V2 G).card + ∑ u ∈ V3 G, G.degree u := by
    rw [← union_V2_V3 G hM.minDeg_ge_two, Finset.sum_union (disjoint_V2_V3 G)]
    congr 1
    rw [Finset.sum_congr rfl (fun v hv => (mem_V2 G).mp hv), Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_eq : 2 * G.edgeFinset.card = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
  have hV_eq : (V2 G).card + (V3 G).card = Fintype.card V := card_V2_add_card_V3 G hM.minDeg_ge_two
  have hE_int : (2 * G.edgeFinset.card : ℤ) = 2 * ((V2 G).card : ℤ) + ∑ u ∈ V3 G, (G.degree u : ℤ) := by
    exact_mod_cast hE_eq.trans hdeg_split
  have hV_int : ((V2 G).card : ℤ) + ((V3 G).card : ℤ) = (Fintype.card V : ℤ) := by
    exact_mod_cast hV_eq
  have hmad_int : 5 * (G.edgeFinset.card : ℤ) < 6 * (Fintype.card V : ℤ) := by exact_mod_cast hmad
  omega

/-- **Borodin–Hartke–Ivanova–Kostochka–West (2008):** Every finite triangle-free graph `G` with
maximum average degree strictly less than $12/5$ admits a graph homomorphism to $C_5$. -/
theorem hom_C5_of_mad_lt_twelve_fifths_proof {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hmad : ∀ S : Finset V, S.Nonempty → 5 * (G.induce (S : Set V)).edgeFinset.card < 6 * S.card) :
    Nonempty (G →g cycleGraph 5) := by
  have hind : ∀ (n : ℕ) (S : Finset V), S.card = n →
      Nonempty (G.induce (S : Set V) →g cycleGraph 5) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hScard
      by_cases hSne : S.Nonempty
      · by_contra hno
        rw [not_nonempty_iff] at hno
        let H := G.induce (S : Set V)
        have hcard_coe : Fintype.card {v : V // v ∈ (S : Set V)} = S.card := Fintype.card_coe S
        have hM : MinC5 H := by
          refine ⟨?_, hno, ?_⟩
          · -- Triangle-freeness is hereditary!
            intro T hT
            have hT' : G.IsNClique 3 (T.map ⟨Subtype.val, Subtype.val_injective⟩) := by
              refine ⟨?_, by rw [Finset.card_map]; exact hT.card_eq⟩
              intro a ha b hb hab
              simp only [Finset.coe_map, Set.mem_image, Function.Embedding.coeFn_mk] at ha hb
              obtain ⟨a', ha', rfl⟩ := ha
              obtain ⟨b', hb', rfl⟩ := hb
              exact SimpleGraph.induce_adj.mp (hT.isClique ha' hb' (fun h => hab (congrArg Subtype.val h)))
            exact htri _ hT'
          · -- Proper induced subgraphs admit homomorphisms by IH!
            intro T hTlt
            let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
            have hT'lt : T'.card < n := by rw [Finset.card_map, ← hScard, ← hcard_coe]; exact hTlt
            obtain ⟨f⟩ := ih T'.card hT'lt T' rfl
            refine ⟨⟨fun x => f ⟨x.1.1, by simp [T']⟩, fun {a b} hab => ?_⟩⟩
            exact f.map_rel (SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp (SimpleGraph.induce_adj.mp hab)))
        exact no_MinC5_of_mad_lt_twelve_fifths hM (by simpa only [hcard_coe] using hmad S hSne)
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        exact ⟨⟨fun x => absurd x.2 (by simp), fun {a} => absurd a.2 (by simp)⟩⟩
  obtain ⟨f⟩ := hind (Finset.univ : Finset V).card Finset.univ rfl
  exact ⟨⟨fun v => f ⟨v, Finset.mem_univ v⟩, fun {a b} hab => f.map_rel (SimpleGraph.induce_adj.mpr hab)⟩⟩

end PentagonThreeCycle
