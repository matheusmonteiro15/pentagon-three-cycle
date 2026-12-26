module

public import PentagonThreeCycle.OddCycleMad

/-!
# Combinatorial `Fin 5` Lemmas for the Sharp $12/5$ $C_5$-Homomorphism Theorem

Self-contained `Fin 5` / `cycleGraph 5` combinatorics supporting the discharging and
reducible-configuration proof of Borodin–Hartke–Ivanova–Kostochka–West (2008) in
`PentagonThreeCycle.HomC5`:

1. Bitmask bridge `Finset (Fin 5) ≃ Fin 32` for fast kernel verification of small `Fin 5`
   subset identities (`nonAdjSet`, `adjSet`, `nonAdjImage`, `adjImage`).
2. `cycle_nonAdj_colorable`: Every cycle of arbitrary length $m \ge 1$ with colour lists
   $L_i \subseteq \mathrm{Fin}\,5$ of size $\ge 3$ admits a cyclic colouring with consecutive
   colours non-adjacent in $C_5$ (needed for acyclicity of the Type-B subgraph).
3. `StrongRow` and `StrongPath`: Transfer-matrix invariants propagated along paths of
   $1$-threads in active Type-B trees, together with the universal hub-solvability lemmas
   covering all single-exit, two-exit, and three-exit tree configurations in H1–H6.
-/

@[expose] public section

open SimpleGraph

namespace PentagonThreeCycle

/-! ### Part 1: Basic `cycleGraph 5` sets and `Fin 32` bitmask bridge -/

/-- Non-neighbours of `a` in `cycleGraph 5` (including `a` itself; cardinality `3`). -/
def nonAdjSet (a : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter (fun b => ¬ (cycleGraph 5).Adj a b)

/-- Neighbours of `a` in `cycleGraph 5` (cardinality `2`). -/
def adjSet (a : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter (fun b => (cycleGraph 5).Adj a b)

/-- Image of a colour set under the non-adjacency relation of `cycleGraph 5`. -/
def nonAdjImage (A : Finset (Fin 5)) : Finset (Fin 5) :=
  A.biUnion nonAdjSet

/-- Image of a colour set under the adjacency relation of `cycleGraph 5`. -/
def adjImage (A : Finset (Fin 5)) : Finset (Fin 5) :=
  A.biUnion adjSet

lemma mem_nonAdjSet {a b : Fin 5} : b ∈ nonAdjSet a ↔ ¬ (cycleGraph 5).Adj a b := by
  simp [nonAdjSet]

lemma mem_adjSet {a b : Fin 5} : b ∈ adjSet a ↔ (cycleGraph 5).Adj a b := by
  simp [adjSet]

lemma mem_nonAdjImage {A : Finset (Fin 5)} {b : Fin 5} :
    b ∈ nonAdjImage A ↔ ∃ a ∈ A, ¬ (cycleGraph 5).Adj a b := by
  simp [nonAdjImage, mem_nonAdjSet]

lemma mem_adjImage {A : Finset (Fin 5)} {b : Fin 5} :
    b ∈ adjImage A ↔ ∃ a ∈ A, (cycleGraph 5).Adj a b := by
  simp [adjImage, mem_adjSet]

lemma nonAdjSet_symm {a b : Fin 5} : b ∈ nonAdjSet a ↔ a ∈ nonAdjSet b := by
  simp only [mem_nonAdjSet]
  exact ⟨fun h hba => h hba.symm, fun h hab => h hab.symm⟩

lemma adj_C5_add_shift (c a b : Fin 5) :
    (cycleGraph 5).Adj (a + c) (b + c) ↔ (cycleGraph 5).Adj a b := by
  revert c a b; decide

lemma adj_C5_sub_shift (c a b : Fin 5) :
    (cycleGraph 5).Adj (a - c) (b - c) ↔ (cycleGraph 5).Adj a b := by
  revert c a b; decide

/-- Bit test for a 5-bit mask `m : Fin 32` at position `x : Fin 5`. -/
def bitMem (m : Fin 32) (x : Fin 5) : Bool :=
  ((m.val >>> x.val) &&& 1) == 1

/-- Convert a 5-bit mask to a `Finset (Fin 5)`. -/
def ofMask (m : Fin 32) : Finset (Fin 5) :=
  Finset.univ.filter (fun x => bitMem m x = true)

/-- Convert a `Finset (Fin 5)` to its 5-bit mask in `Fin 32`. -/
def toMask (S : Finset (Fin 5)) : Fin 32 :=
  ⟨(if (0 : Fin 5) ∈ S then 1 else 0) +
   (if (1 : Fin 5) ∈ S then 2 else 0) +
   (if (2 : Fin 5) ∈ S then 4 else 0) +
   (if (3 : Fin 5) ∈ S then 8 else 0) +
   (if (4 : Fin 5) ∈ S then 16 else 0), by split_ifs <;> omega⟩

lemma bitMem_toMask (S : Finset (Fin 5)) (x : Fin 5) :
    bitMem (toMask S) x = true ↔ x ∈ S := by
  fin_cases x <;> simp only [bitMem, toMask] <;>
    split_ifs <;> simp_all

lemma ofMask_toMask (S : Finset (Fin 5)) : ofMask (toMask S) = S := by
  ext x
  simp [ofMask, bitMem_toMask]

lemma toMask_ofMask (m : Fin 32) : toMask (ofMask m) = m := by
  revert m; decide

lemma mem_ofMask {m : Fin 32} {x : Fin 5} : x ∈ ofMask m ↔ bitMem m x = true := by
  simp [ofMask]

/-- Popcount of a 5-bit mask. -/
def pop5 (m : Fin 32) : ℕ :=
  (if bitMem m 0 then 1 else 0) +
  (if bitMem m 1 then 1 else 0) +
  (if bitMem m 2 then 1 else 0) +
  (if bitMem m 3 then 1 else 0) +
  (if bitMem m 4 then 1 else 0)

lemma card_ofMask (m : Fin 32) : (ofMask m).card = pop5 m := by
  revert m; decide

lemma card_eq_pop5 (S : Finset (Fin 5)) : S.card = pop5 (toMask S) := by
  conv_lhs => rw [← ofMask_toMask S]
  exact card_ofMask (toMask S)

/-- Bitmask of `nonAdjSet a`. -/
def nonAdjMask (a : Fin 5) : Fin 32 :=
  match a with
  | 0 => 13
  | 1 => 26
  | 2 => 21
  | 3 => 11
  | 4 => 22

/-- Bitmask of `adjSet a`. -/
def adjMask (a : Fin 5) : Fin 32 :=
  match a with
  | 0 => 18
  | 1 => 5
  | 2 => 10
  | 3 => 20
  | 4 => 9

lemma ofMask_nonAdjMask (a : Fin 5) : ofMask (nonAdjMask a) = nonAdjSet a := by
  revert a; decide

lemma ofMask_adjMask (a : Fin 5) : ofMask (adjMask a) = adjSet a := by
  revert a; decide

lemma bitMem_nonAdjMask (a b : Fin 5) :
    bitMem (nonAdjMask a) b = true ↔ ¬ (cycleGraph 5).Adj a b := by
  revert a b; decide

lemma bitMem_adjMask (a b : Fin 5) :
    bitMem (adjMask a) b = true ↔ (cycleGraph 5).Adj a b := by
  revert a b; decide

/-- Bitwise union of two 5-bit masks. -/
def or5 (m₁ m₂ : Fin 32) : Fin 32 :=
  ⟨(m₁.val ||| m₂.val) % 32, Nat.mod_lt _ (by omega)⟩

/-- Bitwise intersection of two 5-bit masks. -/
def and5 (m₁ m₂ : Fin 32) : Fin 32 :=
  ⟨(m₁.val &&& m₂.val) % 32, Nat.mod_lt _ (by omega)⟩

/-- Erase bit `x` from a 5-bit mask. -/
def erase5 (m : Fin 32) (x : Fin 5) : Fin 32 :=
  ⟨(m.val &&& (31 - (1 <<< x.val))) % 32, Nat.mod_lt _ (by omega)⟩

/-- Bitmask of `nonAdjImage (ofMask m)`. -/
def nonAdjImg5 (m : Fin 32) : Fin 32 :=
  ⟨(((if bitMem m 0 then 13 else 0) |||
     (if bitMem m 1 then 26 else 0) |||
     (if bitMem m 2 then 21 else 0) |||
     (if bitMem m 3 then 11 else 0) |||
     (if bitMem m 4 then 22 else 0)) % 32), Nat.mod_lt _ (by omega)⟩

/-- Bitmask of `adjImage (ofMask m)`. -/
def adjImg5 (m : Fin 32) : Fin 32 :=
  ⟨(((if bitMem m 0 then 18 else 0) |||
     (if bitMem m 1 then 5 else 0) |||
     (if bitMem m 2 then 10 else 0) |||
     (if bitMem m 3 then 20 else 0) |||
     (if bitMem m 4 then 9 else 0)) % 32), Nat.mod_lt _ (by omega)⟩

lemma ofMask_or5 (m₁ m₂ : Fin 32) : ofMask (or5 m₁ m₂) = ofMask m₁ ∪ ofMask m₂ := by
  revert m₁ m₂; decide

lemma ofMask_and5 (m₁ m₂ : Fin 32) : ofMask (and5 m₁ m₂) = ofMask m₁ ∩ ofMask m₂ := by
  revert m₁ m₂; decide

lemma ofMask_erase5 (m : Fin 32) (x : Fin 5) : ofMask (erase5 m x) = (ofMask m).erase x := by
  revert m x; decide

lemma ofMask_nonAdjImg5 (m : Fin 32) : ofMask (nonAdjImg5 m) = nonAdjImage (ofMask m) := by
  revert m; decide

lemma ofMask_adjImg5 (m : Fin 32) : ofMask (adjImg5 m) = adjImage (ofMask m) := by
  revert m; decide

lemma ofMask_31 : ofMask 31 = (Finset.univ : Finset (Fin 5)) := by decide

lemma toMask_union (A B : Finset (Fin 5)) : toMask (A ∪ B) = or5 (toMask A) (toMask B) := by
  conv_lhs => rw [← ofMask_toMask A, ← ofMask_toMask B, ← ofMask_or5]
  exact toMask_ofMask _

lemma toMask_inter (A B : Finset (Fin 5)) : toMask (A ∩ B) = and5 (toMask A) (toMask B) := by
  conv_lhs => rw [← ofMask_toMask A, ← ofMask_toMask B, ← ofMask_and5]
  exact toMask_ofMask _

lemma toMask_erase (A : Finset (Fin 5)) (x : Fin 5) : toMask (A.erase x) = erase5 (toMask A) x := by
  conv_lhs => rw [← ofMask_toMask A, ← ofMask_erase5]
  exact toMask_ofMask _

lemma toMask_nonAdjSet (a : Fin 5) : toMask (nonAdjSet a) = nonAdjMask a := by
  rw [← ofMask_nonAdjMask a, toMask_ofMask]

lemma toMask_adjSet (a : Fin 5) : toMask (adjSet a) = adjMask a := by
  rw [← ofMask_adjMask a, toMask_ofMask]

lemma toMask_univ : toMask (Finset.univ : Finset (Fin 5)) = 31 := by
  rw [← ofMask_31, toMask_ofMask]

/-! ### Part 2: Basic cardinality and expansion lemmas in `cycleGraph 5` -/

lemma card_nonAdjSet (a : Fin 5) : (nonAdjSet a).card = 3 := by
  revert a; decide

lemma card_adjSet (a : Fin 5) : (adjSet a).card = 2 := by
  revert a; decide

lemma card_nonAdj_image_ge_four {A : Finset (Fin 5)} (hA : 2 ≤ A.card) :
    4 ≤ (nonAdjImage A).card := by
  rw [← ofMask_toMask A] at hA ⊢
  rw [← ofMask_nonAdjImg5, card_ofMask]
  rw [card_ofMask] at hA
  revert hA; generalize toMask A = m; revert m; decide

lemma card_adj_image_ge_two {A : Finset (Fin 5)} (hA : 1 ≤ A.card) :
    2 ≤ (adjImage A).card := by
  rw [← ofMask_toMask A] at hA ⊢
  rw [← ofMask_adjImg5, card_ofMask]
  rw [card_ofMask] at hA
  revert hA; generalize toMask A = m; revert m; decide

lemma card_adj_image_ge_three {A : Finset (Fin 5)} (hA : 2 ≤ A.card) :
    3 ≤ (adjImage A).card := by
  rw [← ofMask_toMask A] at hA ⊢
  rw [← ofMask_adjImg5, card_ofMask]
  rw [card_ofMask] at hA
  revert hA; generalize toMask A = m; revert m; decide

lemma card_adj_image_ge_four {A : Finset (Fin 5)} (hA : 3 ≤ A.card) :
    4 ≤ (adjImage A).card := by
  rw [← ofMask_toMask A] at hA ⊢
  rw [← ofMask_adjImg5, card_ofMask]
  rw [card_ofMask] at hA
  revert hA; generalize toMask A = m; revert m; decide

lemma adj_image_eq_univ_of_card_ge_four {A : Finset (Fin 5)} (hA : 4 ≤ A.card) :
    adjImage A = Finset.univ := by
  rw [← ofMask_toMask A] at hA ⊢
  rw [← ofMask_adjImg5, ← ofMask_31]
  rw [card_ofMask] at hA
  have hm : adjImg5 (toMask A) = 31 := by
    revert hA; generalize toMask A = m; revert m; decide
  rw [hm]

lemma exists_adj_pair_of_card_ge_three {A : Finset (Fin 5)} (hA : 3 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, (cycleGraph 5).Adj a b := by
  rw [← ofMask_toMask A] at hA ⊢
  rw [card_ofMask] at hA
  revert hA; generalize toMask A = m
  suffices ∀ m : Fin 32, 3 ≤ pop5 m →
      ∃ a : Fin 5, bitMem m a = true ∧ ∃ b : Fin 5, bitMem m b = true ∧ (cycleGraph 5).Adj a b by
    intro hA
    obtain ⟨a, ha, b, hb, hab⟩ := this m hA
    exact ⟨a, mem_ofMask.mpr ha, b, mem_ofMask.mpr hb, hab⟩
  decide

lemma nonAdj_union_eq_univ_of_adj {a b : Fin 5} (hab : (cycleGraph 5).Adj a b) :
    nonAdjSet a ∪ nonAdjSet b = Finset.univ := by
  revert a b hab; decide

lemma card_indep_C5_le_two {S : Finset (Fin 5)}
    (hind : ∀ a ∈ S, ∀ b ∈ S, ¬ (cycleGraph 5).Adj a b) : S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_pair_of_card_ge_three (by omega : 3 ≤ S.card)
  exact hind a ha b hb hab

lemma exists_adj_avoiding_adj_pair (c a b : Fin 5) (hab : (cycleGraph 5).Adj a b) :
    ∃ p : Fin 5, (cycleGraph 5).Adj c p ∧ p ≠ a ∧ p ≠ b := by
  revert c a b hab; decide

lemma card_inter_nonAdj_ge_one (a b : Fin 5) :
    1 ≤ (nonAdjSet a ∩ nonAdjSet b).card := by
  revert a b; decide

lemma card_inter_nonAdj_ge_two {a b : Fin 5} (h : ¬ (cycleGraph 5).Adj a b) :
    2 ≤ (nonAdjSet a ∩ nonAdjSet b).card := by
  revert a b h; decide

/-- Two subsets of `Fin 5` whose sizes sum to at least `6` intersect. -/
lemma fin5_inter_nonempty {A B : Finset (Fin 5)} (h : 6 ≤ A.card + B.card) :
    ∃ x : Fin 5, x ∈ A ∧ x ∈ B := by
  by_contra hnone
  push Not at hnone
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr hnone
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hle : (A ∪ B).card ≤ 5 := by
    simpa using Finset.card_le_univ (A ∪ B)
  omega

/-- Direct adjacency hit between two subsets `A, B ⊆ Fin 5` when `|adjImage A| + |B| ≥ 6`. -/
lemma exists_adj_between {A B : Finset (Fin 5)} (h : 6 ≤ (adjImage A).card + B.card) :
    ∃ a ∈ A, ∃ b ∈ B, (cycleGraph 5).Adj a b := by
  obtain ⟨b, hb_img, hbB⟩ := fin5_inter_nonempty h
  obtain ⟨a, haA, hab⟩ := mem_adjImage.mp hb_img
  exact ⟨a, haA, b, hbB, hab⟩

lemma card_erase_ge {A : Finset (Fin 5)} (x : Fin 5) : A.card - 1 ≤ (A.erase x).card := by
  have := Finset.card_erase_le (s := A) (a := x)
  by_cases hx : x ∈ A
  · rw [Finset.card_erase_of_mem hx]
  · rw [Finset.erase_eq_of_notMem hx]; omega

lemma card_inter_ge {A B : Finset (Fin 5)} :
    A.card + B.card - 5 ≤ (A ∩ B).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ 5 := by simpa using Finset.card_le_univ (A ∪ B)
  omega

/-- If `|Aw| ≥ 3`, `|Av1| ≥ 4`, `|Av2| ≥ 3`, there exist `cw ∈ Aw` and distinct neighbours
`cv1 ∈ Av1`, `cv2 ∈ Av2` of `cw` in `C_5`. -/
lemma exists_distinct_adj_targets {Aw Av1 Av2 : Finset (Fin 5)}
    (hw : 3 ≤ Aw.card) (h1 : 4 ≤ Av1.card) (h2 : 3 ≤ Av2.card) :
    ∃ cw ∈ Aw, ∃ cv1 ∈ Av1, ∃ cv2 ∈ Av2,
      cv1 ≠ cv2 ∧ (cycleGraph 5).Adj cw cv1 ∧ (cycleGraph 5).Adj cw cv2 := by
  rw [← ofMask_toMask Aw] at hw ⊢
  rw [← ofMask_toMask Av1] at h1 ⊢
  rw [← ofMask_toMask Av2] at h2 ⊢
  rw [card_ofMask] at hw h1 h2
  revert hw h1 h2
  generalize toMask Aw = mw
  generalize toMask Av1 = m1
  generalize toMask Av2 = m2
  have hbit : ∀ mw m1 m2 : Fin 32, 3 ≤ pop5 mw → 4 ≤ pop5 m1 → 3 ≤ pop5 m2 →
      ∃ cw : Fin 5, bitMem mw cw = true ∧
      ∃ cv1 : Fin 5, bitMem m1 cv1 = true ∧
      ∃ cv2 : Fin 5, bitMem m2 cv2 = true ∧
        cv1 ≠ cv2 ∧ (cycleGraph 5).Adj cw cv1 ∧ (cycleGraph 5).Adj cw cv2 := by
    have hdec : (List.finRange 32).all (fun mw =>
      !(3 ≤ pop5 mw) || (List.finRange 32).all (fun m1 =>
        !(4 ≤ pop5 m1) || (List.finRange 32).all (fun m2 =>
          !(3 ≤ pop5 m2) || (List.finRange 5).any (fun cw =>
            bitMem mw cw && (List.finRange 5).any (fun cv1 =>
              bitMem m1 cv1 && bitMem (adjMask cw) cv1 && (List.finRange 5).any (fun cv2 =>
                bitMem m2 cv2 && bitMem (adjMask cw) cv2 && (cv1 != cv2))))))) = true := by decide
    intro mw m1 m2 hmw hm1 hm2
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_le, List.any_eq_true, true_and,
      Bool.and_eq_true, bne_iff_ne] at hdec
    have hstep := hdec mw
    rcases hstep with hlt | hstep
    · omega
    rcases hstep m1 with hlt | hstep
    · omega
    rcases hstep m2 with hlt | ⟨cw, hcw, cv1, ⟨⟨hcv1, ha1⟩, cv2, ⟨hcv2, ha2⟩, hne⟩⟩
    · omega
    exact ⟨cw, hcw, cv1, hcv1, cv2, hcv2, hne,
      (bitMem_adjMask cw cv1).mp ha1, (bitMem_adjMask cw cv2).mp ha2⟩
  intro hmw hm1 hm2
  obtain ⟨cw, hcw, cv1, hcv1, cv2, hcv2, hne, ha1, ha2⟩ := hbit mw m1 m2 hmw hm1 hm2
  exact ⟨cw, mem_ofMask.mpr hcw, cv1, mem_ofMask.mpr hcv1, cv2, mem_ofMask.mpr hcv2, hne, ha1, ha2⟩

/-! ### Part 3: Cyclic non-adjacency list colouring (`cycle_nonAdj_colorable`) -/

/-- One transition step in the `Fin 32` non-adjacency reachability automaton for `L = nonAdjSet x`. -/
def stepNonAdjMask (m : Fin 32) (x : Fin 5) : Fin 32 :=
  nonAdjImg5 (and5 m (nonAdjMask x))

lemma bitMem_stepNonAdjMask (m : Fin 32) (x c : Fin 5) :
    bitMem (stepNonAdjMask m x) c = true ↔
      ∃ b : Fin 5, bitMem m b = true ∧ ¬ (cycleGraph 5).Adj x b ∧ ¬ (cycleGraph 5).Adj b c := by
  have h : ofMask (stepNonAdjMask m x) = nonAdjImage (ofMask m ∩ nonAdjSet x) := by
    rw [stepNonAdjMask, ofMask_nonAdjImg5, ofMask_and5, ofMask_nonAdjMask]
  rw [← mem_ofMask, h, mem_nonAdjImage]
  constructor
  · rintro ⟨b, hb, hbc⟩
    rw [Finset.mem_inter, mem_ofMask, mem_nonAdjSet] at hb
    exact ⟨b, hb.1, hb.2, hbc⟩
  · rintro ⟨b, hbm, hxb, hbc⟩
    exact ⟨b, Finset.mem_inter.mpr ⟨mem_ofMask.mpr hbm, mem_nonAdjSet.mpr hxb⟩, hbc⟩

/-- The exact 75 reachable triples `(A, B, C)` from `(nonAdjMask 0, nonAdjMask 2, nonAdjMask 3)`
under arbitrary sequences of `stepNonAdjMask · x` transitions. -/
def cycleTable : List (Fin 32 × Fin 32 × Fin 32) :=
  [(11, 15, 31), (11, 22, 27), (11, 30, 31), (11, 31, 27), (11, 31, 31),
   (13, 21, 11), (13, 23, 31), (13, 29, 31), (13, 31, 15), (13, 31, 27),
   (13, 31, 31), (15, 13, 31), (15, 15, 31), (15, 21, 15), (15, 31, 11),
   (15, 31, 15), (15, 31, 31), (21, 23, 26), (21, 23, 31), (21, 31, 29),
   (21, 31, 30), (21, 31, 31), (22, 30, 31), (22, 31, 23), (22, 31, 31),
   (23, 22, 31), (23, 23, 26), (23, 23, 31), (23, 31, 21), (23, 31, 23),
   (23, 31, 30), (23, 31, 31), (26, 27, 31), (26, 31, 30), (26, 31, 31),
   (27, 11, 31), (27, 22, 27), (27, 27, 31), (27, 30, 31), (27, 31, 26),
   (27, 31, 27), (27, 31, 31), (29, 21, 31), (29, 29, 11), (29, 29, 31),
   (29, 31, 13), (29, 31, 29), (29, 31, 31), (30, 26, 31), (30, 30, 31),
   (30, 31, 22), (30, 31, 30), (30, 31, 31), (31, 11, 31), (31, 13, 31),
   (31, 15, 31), (31, 21, 31), (31, 22, 31), (31, 23, 31), (31, 26, 31),
   (31, 27, 31), (31, 29, 15), (31, 29, 31), (31, 30, 31), (31, 31, 11),
   (31, 31, 13), (31, 31, 15), (31, 31, 21), (31, 31, 22), (31, 31, 23),
   (31, 31, 26), (31, 31, 27), (31, 31, 29), (31, 31, 30), (31, 31, 31)]

lemma cycleTable_start : (nonAdjMask 0, nonAdjMask 2, nonAdjMask 3) ∈ cycleTable := by decide

lemma cycleTable_closed :
    cycleTable.all (fun t =>
      (List.finRange 5).all (fun x =>
        (stepNonAdjMask t.1 x, stepNonAdjMask t.2.1 x, stepNonAdjMask t.2.2 x) ∈ cycleTable)) = true := by
  decide

lemma cycleTable_diag :
    cycleTable.all (fun t => bitMem t.1 0 || bitMem t.2.1 2 || bitMem t.2.2 3) = true := by
  decide

/-- Any list `L ⊆ Fin 5` of size `≥ 3` that is NOT equal to `nonAdjSet x` for any `x`
contains a common non-neighbour of every non-adjacent pair `(a, b)`. -/
lemma exists_nonAdj_mid_of_not_nonAdjSet {L : Finset (Fin 5)} (hL : 3 ≤ L.card)
    (hne : ∀ x : Fin 5, L ≠ nonAdjSet x) {a b : Fin 5} (hab : ¬ (cycleGraph 5).Adj a b) :
    ∃ c ∈ L, ¬ (cycleGraph 5).Adj a c ∧ ¬ (cycleGraph 5).Adj c b := by
  have hm_ne : ∀ x : Fin 5, toMask L ≠ nonAdjMask x := by
    intro x h
    apply hne x
    rw [← ofMask_toMask L, h, ofMask_nonAdjMask]
  have hcard : 3 ≤ pop5 (toMask L) := by rwa [← card_eq_pop5]
  suffices ∀ m : Fin 32, 3 ≤ pop5 m → (∀ x : Fin 5, m ≠ nonAdjMask x) →
      ∀ a b : Fin 5, ¬ (cycleGraph 5).Adj a b →
      ∃ c : Fin 5, bitMem m c = true ∧ ¬ (cycleGraph 5).Adj a c ∧ ¬ (cycleGraph 5).Adj c b by
    obtain ⟨c, hc, hac, hcb⟩ := this (toMask L) hcard hm_ne a b hab
    exact ⟨c, (bitMem_toMask L c).mp hc, hac, hcb⟩
  decide

/-- Helper state transition iteration for `cycle_nonAdj_colorable_all_nonAdj_zero`. -/
def cycleGo {m : ℕ} (xs : Fin m → Fin 5) : ∀ k ≤ m, Fin 32 × Fin 32 × Fin 32
  | 0, _ => (nonAdjMask 0, nonAdjMask 2, nonAdjMask 3)
  | k + 1, hk =>
    if _ : k = 0 then (nonAdjMask 0, nonAdjMask 2, nonAdjMask 3)
    else
      let prev := cycleGo xs k (by omega)
      let x := xs ⟨k, by omega⟩
      (stepNonAdjMask prev.1 x, stepNonAdjMask prev.2.1 x, stepNonAdjMask prev.2.2 x)

/-- Cyclic non-adjacency colouring when every list has the form `nonAdjSet (xs i)` and `xs 0 = 0`. -/
lemma cycle_nonAdj_colorable_all_nonAdj_zero {m : ℕ} (hm : 1 ≤ m) (xs : Fin m → Fin 5)
    (hx0 : xs ⟨0, hm⟩ = 0) :
    ∃ c : Fin m → Fin 5,
      (∀ i : Fin m, ¬ (cycleGraph 5).Adj (xs i) (c i)) ∧
      (∀ i : Fin m, ¬ (cycleGraph 5).Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)) := by
  have hmem_table : ∀ (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m), cycleGo xs k hkm ∈ cycleTable := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · simp only [cycleGo, hk0, ↓reduceDIte]
        exact cycleTable_start
      · simp only [cycleGo, hk0, ↓reduceDIte]
        have hprev := ih (by omega) (by omega)
        have hcl := List.all_eq_true.mp cycleTable_closed _ hprev
        have hcl' := List.all_eq_true.mp hcl (xs ⟨k, by omega⟩) (List.mem_finRange _)
        exact of_decide_eq_true hcl'
  have hsound : ∀ (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (s₀ : Fin 5) (d : Fin 5),
      ((s₀ = 0 ∧ bitMem (cycleGo xs k hkm).1 d = true) ∨
       (s₀ = 2 ∧ bitMem (cycleGo xs k hkm).2.1 d = true) ∨
       (s₀ = 3 ∧ bitMem (cycleGo xs k hkm).2.2 d = true)) →
      ∃ f : Fin k → Fin 5,
        f ⟨0, hk⟩ = s₀ ∧
        (∀ i : Fin k, ¬ (cycleGraph 5).Adj (xs ⟨i.val, by omega⟩) (f i)) ∧
        (∀ (i : ℕ) (hi : i + 1 < k), ¬ (cycleGraph 5).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) ∧
        ¬ (cycleGraph 5).Adj (f ⟨k - 1, by omega⟩) d := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      intro s₀ d hbit
      by_cases hk0 : k = 0
      · subst hk0
        simp only [cycleGo, ↓reduceDIte] at hbit
        refine ⟨fun _ => s₀, rfl, ?_, ?_, ?_⟩
        · intro i
          have hi0 : i.val = 0 := by omega
          have hxi : xs ⟨i.val, by omega⟩ = 0 := by
            rw [show (⟨i.val, by omega⟩ : Fin m) = ⟨0, hm⟩ from Fin.ext hi0, hx0]
          rw [hxi]
          rcases hbit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (dsimp only; decide)
        · intro i hi; omega
        · rcases hbit with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
            exact (bitMem_nonAdjMask _ d).mp hb
      · simp only [cycleGo, hk0, ↓reduceDIte] at hbit
        have hstep : ∃ b : Fin 5,
            ((s₀ = 0 ∧ bitMem (cycleGo xs k (by omega)).1 b = true) ∨
             (s₀ = 2 ∧ bitMem (cycleGo xs k (by omega)).2.1 b = true) ∨
             (s₀ = 3 ∧ bitMem (cycleGo xs k (by omega)).2.2 b = true)) ∧
            ¬ (cycleGraph 5).Adj (xs ⟨k, by omega⟩) b ∧ ¬ (cycleGraph 5).Adj b d := by
          rcases hbit with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
          · obtain ⟨b, hb1, hxb, hbd⟩ := (bitMem_stepNonAdjMask _ _ _).mp hb
            exact ⟨b, Or.inl ⟨rfl, hb1⟩, hxb, hbd⟩
          · obtain ⟨b, hb1, hxb, hbd⟩ := (bitMem_stepNonAdjMask _ _ _).mp hb
            exact ⟨b, Or.inr (Or.inl ⟨rfl, hb1⟩), hxb, hbd⟩
          · obtain ⟨b, hb1, hxb, hbd⟩ := (bitMem_stepNonAdjMask _ _ _).mp hb
            exact ⟨b, Or.inr (Or.inr ⟨rfl, hb1⟩), hxb, hbd⟩
        obtain ⟨b, hb_prev, hxb, hbd⟩ := hstep
        obtain ⟨f, hf0, hfL, hfadj, hflast⟩ := ih (by omega) (by omega) s₀ b hb_prev
        refine ⟨fun i => if hi : i.val < k then f ⟨i.val, hi⟩ else b, ?_, ?_, ?_, ?_⟩
        · have h0lt : 0 < k := by omega
          simp [h0lt, hf0]
        · intro i
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte]; exact hfL ⟨i.val, hi⟩
          · have hik : i.val = k := by omega
            simp only [hi, ↓reduceDIte]
            rw [show (⟨i.val, by omega⟩ : Fin m) = ⟨k, by omega⟩ from Fin.ext hik]
            exact hxb
        · intro i hi
          by_cases hi1 : i + 1 < k
          · have hi0 : i < k := by omega
            simp only [hi0, hi1, ↓reduceDIte]
            exact hfadj i hi1
          · have hi0 : i < k := by omega
            have hik : i = k - 1 := by omega
            simp only [hi0, hi1, ↓reduceDIte]
            rw [show (⟨i, hi0⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext hik]
            exact hflast
        · have hnot : ¬ (k < k) := lt_irrefl k
          simp only [Nat.add_sub_cancel, hnot, ↓reduceDIte]
          exact hbd
  have hdiag := List.all_eq_true.mp cycleTable_diag (cycleGo xs m le_rfl) (hmem_table m hm le_rfl)
  simp only [Bool.or_eq_true] at hdiag
  have hex : ∃ s₀ : Fin 5,
      (s₀ = 0 ∧ bitMem (cycleGo xs m le_rfl).1 s₀ = true) ∨
      (s₀ = 2 ∧ bitMem (cycleGo xs m le_rfl).2.1 s₀ = true) ∨
      (s₀ = 3 ∧ bitMem (cycleGo xs m le_rfl).2.2 s₀ = true) := by
    rcases hdiag with (h0 | h2) | h3
    · exact ⟨0, Or.inl ⟨rfl, h0⟩⟩
    · exact ⟨2, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
    · exact ⟨3, Or.inr (Or.inr ⟨rfl, h3⟩)⟩
  obtain ⟨s₀, hs₀⟩ := hex
  obtain ⟨f, hf0, hfL, hfadj, hflast⟩ := hsound m hm le_rfl s₀ s₀ hs₀
  refine ⟨f, hfL, fun i => ?_⟩
  by_cases hi : i.val + 1 < m
  · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hi
    have hfeq : f ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = f ⟨i.val + 1, hi⟩ :=
      congrArg f (Fin.ext hmod)
    rw [hfeq]
    exact hfadj i.val hi
  · have him : i.val = m - 1 := by omega
    have hmod : (i.val + 1) % m = 0 := by
      rw [show i.val + 1 = m by omega, Nat.mod_self]
    have h1 : f i = f ⟨m - 1, by omega⟩ := congrArg f (Fin.ext him)
    have h2 : f ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = s₀ := by
      rw [← hf0]; exact congrArg f (Fin.ext hmod)
    rw [h1, h2]
    exact hflast

/-- **Cyclic Non-Adjacency List Colouring Lemma:** For any `m ≥ 1` and any family of lists
`L : Fin m → Finset (Fin 5)` with `3 ≤ (L i).card`, there exists a cyclic colouring
`c : Fin m → Fin 5` with `c i ∈ L i` and `¬ (cycleGraph 5).Adj (c i) (c (i + 1 mod m))`. -/
theorem cycle_nonAdj_colorable {m : ℕ} (hm : 1 ≤ m) (L : Fin m → Finset (Fin 5))
    (hL : ∀ i : Fin m, 3 ≤ (L i).card) :
    ∃ c : Fin m → Fin 5,
      (∀ i : Fin m, c i ∈ L i) ∧
      (∀ i : Fin m, ¬ (cycleGraph 5).Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)) := by
  classical
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hall : ∀ i : Fin (m + 1), ∃ x : Fin 5, L i = nonAdjSet x
    · -- All lists are of the form `nonAdjSet (xs i)`: shift by `-xs 0`!
      choose xs hxs using hall
      let shift := xs ⟨0, Nat.succ_pos m⟩
      let xs' : Fin (m + 1) → Fin 5 := fun i => xs i - shift
      have hx0 : xs' ⟨0, Nat.succ_pos m⟩ = 0 := sub_self shift
      obtain ⟨c', hc'L, hc'adj⟩ :=
        cycle_nonAdj_colorable_all_nonAdj_zero (Nat.succ_pos m) xs' hx0
      refine ⟨fun i => c' i + shift, fun i => ?_, fun i => ?_⟩
      · rw [hxs i, mem_nonAdjSet]
        have h := hc'L i
        rwa [← adj_C5_add_shift shift (xs' i) (c' i), sub_add_cancel] at h
      · exact (adj_C5_add_shift shift (c' i) _).not.mpr (hc'adj i)
    · -- Some index `j` has `L j` NOT of the form `nonAdjSet x`!
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      by_cases hm0 : m = 0
      · subst hm0
        have hpos : 0 < (L ⟨0, Nat.succ_pos 0⟩).card := by
          have := hL ⟨0, Nat.succ_pos 0⟩; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        refine ⟨fun _ => a, fun i => ?_, fun i => (cycleGraph 5).loopless.irrefl a⟩
        have hi : i = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
        rw [hi]; exact ha
      · -- Delete index `j` from the cycle of length `m + 1 ≥ 2`, colour length `m`, and insert `j`!
        have hm1 : 1 ≤ m := by omega
        -- Map `Fin m` into `Fin (m + 1)` skipping `j` in cyclic order:
        -- idx k = (j + 1 + k) % (m + 1) for k = 0 .. m - 1!
        let idx : Fin m → Fin (m + 1) := fun k =>
          ⟨(j.val + 1 + k.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
        let L' : Fin m → Finset (Fin 5) := fun k => L (idx k)
        obtain ⟨c', hc'L, hc'adj⟩ := ih hm1 L' (fun k => hL (idx k))
        -- Endpoints adjacent to `j` in the cycle are `k_prev = m - 1` and `k_next = 0`
        let k_prev : Fin m := ⟨m - 1, by omega⟩
        let k_next : Fin m := ⟨0, hm1⟩
        have h_nonadj_ends : ¬ (cycleGraph 5).Adj (c' k_prev) (c' k_next) := by
          have h := hc'adj k_prev
          have h0 : (k_prev.val + 1) % m = 0 := by
            simp only [k_prev]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
          have hkeq : (⟨(k_prev.val + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = k_next :=
            Fin.ext h0
          rwa [hkeq] at h
        obtain ⟨cj, hcjL, hprev_j, hj_next⟩ :=
          exists_nonAdj_mid_of_not_nonAdjSet (hL j) hj h_nonadj_ends
        -- Reconstruct colouring on `Fin (m + 1)` via offset `d = (i + (m + 1) - j) % (m + 1)`
        let off : Fin (m + 1) → ℕ := fun i => (i.val + (m + 1) - j.val) % (m + 1)
        have hoff_lt : ∀ i : Fin (m + 1), off i < m + 1 := fun i => Nat.mod_lt _ (Nat.succ_pos m)
        have hoff_zero : ∀ i : Fin (m + 1), off i = 0 ↔ i = j := by
          intro i
          simp only [off]
          constructor
          · intro h
            by_cases hij : j.val ≤ i.val
            · have hlt : i.val - j.val < m + 1 := by omega
              have heq : i.val + (m + 1) - j.val = (i.val - j.val) + (m + 1) := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at h
              exact Fin.ext (by omega)
            · have hlt : i.val + (m + 1) - j.val < m + 1 := by omega
              rw [Nat.mod_eq_of_lt hlt] at h; omega
          · rintro rfl
            rw [Nat.add_sub_cancel_left, Nat.mod_self]
        have hidx_off : ∀ i : Fin (m + 1), ∀ hi : off i ≠ 0,
            idx ⟨off i - 1, by have := hoff_lt i; omega⟩ = i := by
          intro i hi
          have hlt := hoff_lt i
          apply Fin.ext
          dsimp only [idx, off] at hi ⊢
          by_cases hij : j.val ≤ i.val
          · have hlt' : i.val - j.val < m + 1 := by omega
            have heq : i.val + (m + 1) - j.val = (i.val - j.val) + (m + 1) := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt'] at hi ⊢
            have hsum : j.val + 1 + (i.val - j.val - 1) = i.val := by omega
            rw [hsum, Nat.mod_eq_of_lt i.isLt]
          · have hlt' : i.val + (m + 1) - j.val < m + 1 := by omega
            rw [Nat.mod_eq_of_lt hlt'] at hi ⊢
            have hsum : j.val + 1 + (i.val + (m + 1) - j.val - 1) = i.val + (m + 1) := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        have hoff_succ : ∀ i : Fin (m + 1),
            off ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ =
              (off i + 1) % (m + 1) := by
          intro i
          dsimp only [off]
          by_cases hi : i.val + 1 < m + 1
          · rw [Nat.mod_eq_of_lt hi]
            have h1 : i.val + 1 + (m + 1) - j.val = (i.val + (m + 1) - j.val) + 1 := by omega
            rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
          · have him : i.val = m := by omega
            rw [show i.val + 1 = m + 1 by omega, Nat.mod_self, him]
            have h1 : m + (m + 1) - j.val + 1 = (0 + (m + 1) - j.val) + (m + 1) := by omega
            rw [← Nat.add_mod_right (0 + (m + 1) - j.val) (m + 1), ← h1,
              Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
        let c : Fin (m + 1) → Fin 5 := fun i =>
          if hi : off i = 0 then cj else c' ⟨off i - 1, by have := hoff_lt i; omega⟩
        refine ⟨c, fun i => ?_, fun i => ?_⟩
        · by_cases hi : off i = 0
          · simp only [c, hi, ↓reduceDIte]
            rw [(hoff_zero i).mp hi]; exact hcjL
          · simp only [c, hi, ↓reduceDIte]
            have h := hc'L ⟨off i - 1, by have := hoff_lt i; omega⟩
            dsimp only [L'] at h
            rwa [hidx_off i hi] at h
        · set inext : Fin (m + 1) := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
          have hns := hoff_succ i
          have hlt := hoff_lt i
          by_cases hi0 : off i = 0
          · have hns1 : off inext = 1 := by
              rw [hns, hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
            have hns_ne : off inext ≠ 0 := by omega
            simp only [c, hi0, hns_ne, ↓reduceDIte]
            have hkeq : (⟨off inext - 1, by have := hoff_lt inext; omega⟩ : Fin m) = k_next :=
              Fin.ext (by simp [k_next, hns1])
            rw [hkeq]; exact hj_next
          · by_cases him : off i = m
            · have hns0 : off inext = 0 := by
                rw [hns, him, Nat.mod_self]
              simp only [c, hi0, hns0, ↓reduceDIte]
              have hkeq : (⟨off i - 1, by omega⟩ : Fin m) = k_prev :=
                Fin.ext (by simp [k_prev, him])
              rw [hkeq]; exact hprev_j
            · have hns_eq : off inext = off i + 1 := by
                rw [hns, Nat.mod_eq_of_lt (by omega : off i + 1 < m + 1)]
              have hns_ne : off inext ≠ 0 := by omega
              simp only [c, hi0, hns_ne, ↓reduceDIte]
              have hk : off i - 1 + 1 < m := by omega
              have h := hc'adj ⟨off i - 1, by omega⟩
              have hkeq : (⟨off inext - 1, by have := hoff_lt inext; omega⟩ : Fin m) =
                  ⟨((⟨off i - 1, by omega⟩ : Fin m).val + 1) % m, Nat.mod_lt _ hm1⟩ := by
                apply Fin.ext
                dsimp only
                rw [Nat.mod_eq_of_lt hk]
                omega
              rw [hkeq]; exact h

/-! ### Part 4: `StrongRow`, `StrongPath`, and Universal Hub-Solvability Lemmas -/

/-- A subset of `Fin 5` that either has cardinality at least `4` or is `nonAdjSet x` for some `x`. -/
def StrongRow (R : Finset (Fin 5)) : Prop :=
  4 ≤ R.card ∨ ∃ x : Fin 5, R = nonAdjSet x

/-- Transfer-matrix invariant for paths of `1`-threads in active Type-B trees. -/
def StrongPath (M : Fin 5 → Finset (Fin 5)) : Prop :=
  (∀ a : Fin 5, StrongRow (M a)) ∧
  (∀ a b : Fin 5, a ≠ b → 4 ≤ (M a ∪ M b).card) ∧
  (∀ a b : Fin 5, (cycleGraph 5).Adj a b → M a ∪ M b = Finset.univ)

lemma strongRow_card_ge_three {R : Finset (Fin 5)} (h : StrongRow R) : 3 ≤ R.card := by
  rcases h with h4 | ⟨x, rfl⟩
  · omega
  · rw [card_nonAdjSet]

lemma strongPath_card_ge_three {M : Fin 5 → Finset (Fin 5)} (hM : StrongPath M) (a : Fin 5) :
    3 ≤ (M a).card :=
  strongRow_card_ge_three (hM.1 a)

lemma strongPath_nonAdj : StrongPath nonAdjSet := by
  refine ⟨fun a => Or.inr ⟨a, rfl⟩, fun a b hab => ?_, fun a b hab => nonAdj_union_eq_univ_of_adj hab⟩
  have h : nonAdjSet a ∪ nonAdjSet b = nonAdjImage ({a, b} : Finset (Fin 5)) := by
    ext x; simp [nonAdjImage]
  rw [h]
  exact card_nonAdj_image_ge_four (by rw [Finset.card_pair hab])

lemma strongPath_step {M : Fin 5 → Finset (Fin 5)} (hM : StrongPath M)
    {L : Finset (Fin 5)} (hL : 3 ≤ L.card) :
    StrongPath (fun a => nonAdjImage (M a ∩ L)) := by
  refine ⟨fun a => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · have hge1 : 1 ≤ (M a ∩ L).card := by
      have := strongPath_card_ge_three hM a
      have := card_inter_ge (A := M a) (B := L); omega
    by_cases h2 : 2 ≤ (M a ∩ L).card
    · exact Or.inl (card_nonAdj_image_ge_four h2)
    · have h1 : (M a ∩ L).card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      refine Or.inr ⟨x, ?_⟩
      simp [nonAdjImage, hx]
  · have h4 : 4 ≤ (M a ∪ M b).card := hM.2.1 a b hab
    have hge2 : 2 ≤ ((M a ∪ M b) ∩ L).card := by
      have := card_inter_ge (A := M a ∪ M b) (B := L); omega
    have hunion : nonAdjImage (M a ∩ L) ∪ nonAdjImage (M b ∩ L) =
        nonAdjImage ((M a ∪ M b) ∩ L) := by
      ext x
      simp only [nonAdjImage, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro (⟨y, ⟨h1, hL⟩, hx⟩ | ⟨y, ⟨h2, hL⟩, hx⟩)
        · exact ⟨y, ⟨Or.inl h1, hL⟩, hx⟩
        · exact ⟨y, ⟨Or.inr h2, hL⟩, hx⟩
      · rintro ⟨y, ⟨h1 | h2, hL⟩, hx⟩
        · exact Or.inl ⟨y, ⟨h1, hL⟩, hx⟩
        · exact Or.inr ⟨y, ⟨h2, hL⟩, hx⟩
    rw [hunion]
    exact card_nonAdj_image_ge_four hge2
  · have huniv : M a ∪ M b = Finset.univ := hM.2.2 a b hab
    have hunion : nonAdjImage (M a ∩ L) ∪ nonAdjImage (M b ∩ L) = nonAdjImage L := by
      ext x
      have : (x ∈ nonAdjImage (M a ∩ L) ∨ x ∈ nonAdjImage (M b ∩ L)) ↔
          x ∈ nonAdjImage ((M a ∪ M b) ∩ L) := by
        simp only [nonAdjImage, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro (⟨y, ⟨h1, hL⟩, hx⟩ | ⟨y, ⟨h2, hL⟩, hx⟩)
          · exact ⟨y, ⟨Or.inl h1, hL⟩, hx⟩
          · exact ⟨y, ⟨Or.inr h2, hL⟩, hx⟩
        · rintro ⟨y, ⟨h1 | h2, hL⟩, hx⟩
          · exact Or.inl ⟨y, ⟨h1, hL⟩, hx⟩
          · exact Or.inr ⟨y, ⟨h2, hL⟩, hx⟩
      rw [Finset.mem_union, this, huniv, Finset.univ_inter]
    rw [hunion]
    obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_pair_of_card_ge_three hL
    apply Finset.eq_univ_of_forall
    intro x
    have hx : x ∈ nonAdjSet u ∪ nonAdjSet v := by
      rw [nonAdj_union_eq_univ_of_adj huv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hxu | hxv
    · exact Finset.mem_biUnion.mpr ⟨u, hu, hxu⟩
    · exact Finset.mem_biUnion.mpr ⟨v, hv, hxv⟩

/-- Shifting domain and codomain of a `StrongPath` matrix by a constant `c : Fin 5` preserves
`StrongPath`. -/
lemma strongPath_shift {M : Fin 5 → Finset (Fin 5)} (hM : StrongPath M) (c : Fin 5) :
    StrongPath (fun a => (M (a + c)).image (· - c)) := by
  have hinj : Function.Injective (fun x : Fin 5 => x - c) := fun x y h => by
    simpa using congrArg (· + c) h
  refine ⟨fun a => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · rcases hM.1 (a + c) with h4 | ⟨x, hx⟩
    · left; rwa [Finset.card_image_of_injective _ hinj]
    · right
      refine ⟨x - c, ?_⟩
      dsimp only
      rw [hx]
      ext y
      simp only [Finset.mem_image, mem_nonAdjSet]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (adj_C5_sub_shift c x z).not.mpr hz
      · intro hy
        refine ⟨y + c, ?_, add_sub_cancel_right y c⟩
        have h := (adj_C5_add_shift c (x - c) y).not.mpr hy
        rwa [sub_add_cancel] at h
  · rw [← Finset.image_union, Finset.card_image_of_injective _ hinj]
    exact hM.2.1 (a + c) (b + c) (fun h => hab (add_right_cancel h))
  · rw [← Finset.image_union, hM.2.2 (a + c) (b + c) ((adj_C5_add_shift c a b).mpr hab)]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨y + c, add_sub_cancel_right y c⟩

lemma strongPath_union_ge_four {M : Fin 5 → Finset (Fin 5)} (hM : StrongPath M)
    {A : Finset (Fin 5)} (hA : 2 ≤ A.card) : 4 ≤ (A.biUnion M).card := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  calc 4 ≤ (M a ∪ M b).card := hM.2.1 a b hab
    _ ≤ (A.biUnion M).card := Finset.card_le_card (Finset.union_subset
        (Finset.subset_biUnion_of_mem M ha) (Finset.subset_biUnion_of_mem M hb))

lemma strongPath_union_eq_univ {M : Fin 5 → Finset (Fin 5)} (hM : StrongPath M)
    {A : Finset (Fin 5)} (hA : 3 ≤ A.card) : A.biUnion M = Finset.univ := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_pair_of_card_ge_three hA
  apply Finset.eq_univ_of_forall
  intro x
  have hx : x ∈ M a ∪ M b := by rw [hM.2.2 a b hab]; exact Finset.mem_univ x
  rcases Finset.mem_union.mp hx with hxa | hxb
  · exact Finset.mem_biUnion.mpr ⟨a, ha, hxa⟩
  · exact Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩

/-- Prepending a `1`-thread step with side-list `L` (`3 ≤ L.card`) preserves `StrongPath`. -/
lemma strongPath_prestep {M : Fin 5 → Finset (Fin 5)} (hM : StrongPath M)
    {L : Finset (Fin 5)} (hL : 3 ≤ L.card) :
    StrongPath (fun a => (nonAdjSet a ∩ L).biUnion M) := by
  refine ⟨fun a => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · have hge1 : 1 ≤ (nonAdjSet a ∩ L).card := by
      have := card_nonAdjSet a
      have := card_inter_ge (A := nonAdjSet a) (B := L); omega
    by_cases h2 : 2 ≤ (nonAdjSet a ∩ L).card
    · exact Or.inl (strongPath_union_ge_four hM h2)
    · have h1 : (nonAdjSet a ∩ L).card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      simpa [hx] using hM.1 x
  · have h4 : 4 ≤ (nonAdjSet a ∪ nonAdjSet b).card := strongPath_nonAdj.2.1 a b hab
    have hge2 : 2 ≤ ((nonAdjSet a ∪ nonAdjSet b) ∩ L).card := by
      have := card_inter_ge (A := nonAdjSet a ∪ nonAdjSet b) (B := L); omega
    have hunion : (nonAdjSet a ∩ L).biUnion M ∪ (nonAdjSet b ∩ L).biUnion M =
        ((nonAdjSet a ∪ nonAdjSet b) ∩ L).biUnion M := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro (⟨y, ⟨h1, hL⟩, hx⟩ | ⟨y, ⟨h2, hL⟩, hx⟩)
        · exact ⟨y, ⟨Or.inl h1, hL⟩, hx⟩
        · exact ⟨y, ⟨Or.inr h2, hL⟩, hx⟩
      · rintro ⟨y, ⟨h1 | h2, hL⟩, hx⟩
        · exact Or.inl ⟨y, ⟨h1, hL⟩, hx⟩
        · exact Or.inr ⟨y, ⟨h2, hL⟩, hx⟩
    rw [hunion]
    exact strongPath_union_ge_four hM hge2
  · have huniv : nonAdjSet a ∪ nonAdjSet b = Finset.univ := nonAdj_union_eq_univ_of_adj hab
    have hunion : (nonAdjSet a ∩ L).biUnion M ∪ (nonAdjSet b ∩ L).biUnion M = L.biUnion M := by
      ext x
      have : (x ∈ (nonAdjSet a ∩ L).biUnion M ∨ x ∈ (nonAdjSet b ∩ L).biUnion M) ↔
          x ∈ ((nonAdjSet a ∪ nonAdjSet b) ∩ L).biUnion M := by
        simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro (⟨y, ⟨h1, hL⟩, hx⟩ | ⟨y, ⟨h2, hL⟩, hx⟩)
          · exact ⟨y, ⟨Or.inl h1, hL⟩, hx⟩
          · exact ⟨y, ⟨Or.inr h2, hL⟩, hx⟩
        · rintro ⟨y, ⟨h1 | h2, hL⟩, hx⟩
          · exact Or.inl ⟨y, ⟨h1, hL⟩, hx⟩
          · exact Or.inr ⟨y, ⟨h2, hL⟩, hx⟩
      rw [Finset.mem_union, this, huniv, Finset.univ_inter]
    rw [hunion]
    exact strongPath_union_eq_univ hM hL

/-- Single-exit self-avoidance (`z = w`): when `r_T`'s 2-thread goes to the exit vertex `w`
itself, at least `4` colours are still realizable at `w`! -/
lemma strongPath_self_avoid_ge_four {M : Fin 5 → Finset (Fin 5)} (hM : StrongPath M)
    {L : Finset (Fin 5)} (hL : 3 ≤ L.card) :
    4 ≤ (Finset.univ.filter (fun w : Fin 5 => ∃ r ∈ L, r ≠ w ∧ w ∈ M r)).card := by
  set S := Finset.univ.filter (fun w : Fin 5 => ∃ r ∈ L, r ≠ w ∧ w ∈ M r)
  by_contra hlt
  have hcompl : 2 ≤ (Finset.univ \ S).card := by
    have h1 : (Finset.univ \ S).card = (Finset.univ : Finset (Fin 5)).card - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
    have h2 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
  have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
  have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
  have ha_miss : ∀ r ∈ L, r ≠ a → a ∉ M r := by
    intro r hr hra haM; exact haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, r, hr, hra, haM⟩)
  have hb_miss : ∀ r ∈ L, r ≠ b → b ∉ M r := by
    intro r hr hrb hbM; exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, r, hr, hrb, hbM⟩)
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_pair_of_card_ge_three hL
  -- Any w ∉ {u, v} is in M u ∪ M v = univ, so w ∈ S! Hence {a, b} = {u, v}!
  have ha_uv : a = u ∨ a = v := by
    by_contra hne; push Not at hne
    have hmem : a ∈ M u ∪ M v := by rw [hM.2.2 u v huv]; exact Finset.mem_univ a
    rcases Finset.mem_union.mp hmem with h | h
    · exact ha_miss u hu (Ne.symm hne.1) h
    · exact ha_miss v hv (Ne.symm hne.2) h
  have hb_uv : b = u ∨ b = v := by
    by_contra hne; push Not at hne
    have hmem : b ∈ M u ∪ M v := by rw [hM.2.2 u v huv]; exact Finset.mem_univ b
    rcases Finset.mem_union.mp hmem with h | h
    · exact hb_miss u hu (Ne.symm hne.1) h
    · exact hb_miss v hv (Ne.symm hne.2) h
  have hadj_ab : (cycleGraph 5).Adj a b := by
    rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
    · exact absurd rfl hab
    · exact huv
    · exact huv.symm
    · exact absurd rfl hab
  -- Pick a 3rd vertex d ∈ L \ {a, b}
  have hsub : 1 ≤ (L \ {a, b}).card := by
    have h1 := Finset.card_sdiff_add_card_inter L {a, b}
    have h2 : (L ∩ {a, b}).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [Finset.card_pair hab])
    omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hsub
  obtain ⟨hdL, hd_not⟩ := Finset.mem_sdiff.mp hd
  have hda : d ≠ a := fun h => hd_not (by simp [h])
  have hdb : d ≠ b := fun h => hd_not (by simp [h])
  -- Both a and b are missing from M d!
  have hda_miss : a ∉ M d := ha_miss d hdL hda
  have hdb_miss : b ∉ M d := hb_miss d hdL hdb
  have hMd_le : (M d).card ≤ 3 := by
    have hsub' : M d ⊆ Finset.univ \ {a, b} := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hda_miss hx
      · exact hdb_miss hx
    calc (M d).card ≤ (Finset.univ \ ({a, b} : Finset (Fin 5))).card := Finset.card_le_card hsub'
      _ = 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_pair hab]
        decide
  -- By StrongRow (M d), M d must be nonAdjSet x for some x; impossible since a ~ b are both missing!
  rcases hM.1 d with h4 | ⟨x, hx⟩
  · omega
  · rw [hx, mem_nonAdjSet, not_not] at hda_miss hdb_miss
    have hno_tri : ∀ a b x : Fin 5, (cycleGraph 5).Adj a b →
        (cycleGraph 5).Adj x a → (cycleGraph 5).Adj x b → False := by decide
    exact hno_tri a b x hadj_ab hda_miss hdb_miss

/-- The 11 bitmasks in `Fin 32` corresponding to `StrongRow` subsets. -/
def strongRowMasks : List (Fin 32) :=
  [13, 26, 21, 11, 22, 30, 29, 27, 23, 15, 31]

lemma toMask_mem_strongRowMasks {R : Finset (Fin 5)} (hR : StrongRow R) :
    toMask R ∈ strongRowMasks := by
  rcases hR with h4 | ⟨x, rfl⟩
  · rw [card_eq_pop5] at h4
    revert h4; generalize toMask R = m; revert m; decide
  · rw [toMask_nonAdjSet]; revert x; decide

/-- **Hub Lemma B (Check B):** For `StrongPath M`, `|L| ≥ 3`, `|Lw| ≥ 3`, `|Sv| ≥ 4`,
there exist `cr ∈ L`, `cw ∈ M cr ∩ Lw`, and `cv ∈ Sv \ {cr}` adjacent to `cw` in `C_5`. -/
lemma strongPath_adj_avoiding_root {M : Fin 5 → Finset (Fin 5)} (hM : StrongPath M)
    {L Lw Sv : Finset (Fin 5)} (hL : 3 ≤ L.card) (hLw : 3 ≤ Lw.card) (hSv : 4 ≤ Sv.card) :
    ∃ cr ∈ L, ∃ cw ∈ M cr ∩ Lw, ∃ cv ∈ Sv, cv ≠ cr ∧ (cycleGraph 5).Adj cw cv := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_pair_of_card_ge_three hL
  -- Shift everything by `-a` so `a` becomes `0` and `b` becomes `b - a` (which is `1` or `4`!)
  let M' : Fin 5 → Finset (Fin 5) := fun x => (M (x + a)).image (· - a)
  let Lw' : Finset (Fin 5) := Lw.image (· - a)
  let Sv' : Finset (Fin 5) := Sv.image (· - a)
  have hinj : Function.Injective (fun x : Fin 5 => x - a) := fun x y h => by
    simpa using congrArg (· + a) h
  have hM' : StrongPath M' := strongPath_shift hM a
  have hLw' : 3 ≤ Lw'.card := by rwa [Finset.card_image_of_injective _ hinj]
  have hSv' : 4 ≤ Sv'.card := by rwa [Finset.card_image_of_injective _ hinj]
  let b' : Fin 5 := b - a
  have h0b' : (cycleGraph 5).Adj 0 b' := by
    have h := (adj_C5_sub_shift a a b).mpr hab
    rwa [sub_self] at h
  have hba : b' + a = b := sub_add_cancel b a
  have h0a : (0 : Fin 5) + a = a := zero_add a
  have hu : M' 0 ∪ M' b' = Finset.univ := hM'.2.2 0 b' h0b'
  -- Bitmask verification over strongRowMasks for (M' 0, M' b') with union = 31!
  have hcheck :
      (List.finRange 5).all (fun b' =>
        !(decide ((cycleGraph 5).Adj 0 b')) ||
        strongRowMasks.all (fun ra =>
          strongRowMasks.all (fun rb =>
            !(or5 ra rb == 31) ||
            (List.finRange 32).all (fun mlw =>
              !(3 ≤ pop5 mlw) ||
              (List.finRange 32).all (fun msv =>
                !(4 ≤ pop5 msv) ||
                (((and5 (adjImg5 (and5 ra mlw)) (erase5 msv 0)).val != 0) ||
                 ((and5 (adjImg5 (and5 rb mlw)) (erase5 msv b')).val != 0))))))) = true := by
    decide
  have hra : toMask (M' 0) ∈ strongRowMasks := toMask_mem_strongRowMasks (hM'.1 0)
  have hrb : toMask (M' b') ∈ strongRowMasks := toMask_mem_strongRowMasks (hM'.1 b')
  have hor : or5 (toMask (M' 0)) (toMask (M' b')) = 31 := by
    rw [← toMask_union, hu, toMask_univ]
  have hpopw : 3 ≤ pop5 (toMask Lw') := by rwa [← card_eq_pop5]
  have hpopv : 4 ≤ pop5 (toMask Sv') := by rwa [← card_eq_pop5]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, not_le,
    bne_iff_ne] at hcheck
  have hs1 := hcheck b'
  rcases hs1 with hna | hs2
  · exact absurd h0b' hna
  have hs3 := hs2 (toMask (M' 0)) hra (toMask (M' b')) hrb
  rcases hs3 with hne | hs4
  · exact absurd hor hne
  have hs5 := hs4 (toMask Lw')
  rcases hs5 with hlt | hs6
  · omega
  have hs7 := hs6 (toMask Sv')
  rcases hs7 with hlt | hhit
  · omega
  -- Helper: nonzero mask implies nonempty ofMask
  have hne_zero : ∀ (m : Fin 32), m.val ≠ 0 → ∃ y : Fin 5, y ∈ ofMask m := by
    intro m hm
    have : ∃ y : Fin 5, bitMem m y = true := by revert m hm; decide
    obtain ⟨y, hy⟩ := this
    exact ⟨y, mem_ofMask.mpr hy⟩
  -- Helper to lift a witness back by `+ a`
  have hlift : ∀ (x : Fin 5) (hx : x + a ∈ L),
      (and5 (adjImg5 (and5 (toMask (M' x)) (toMask Lw'))) (erase5 (toMask Sv') x)).val ≠ 0 →
      ∃ cr ∈ L, ∃ cw ∈ M cr ∩ Lw, ∃ cv ∈ Sv, cv ≠ cr ∧ (cycleGraph 5).Adj cw cv := by
    intro x hx hnz
    obtain ⟨cv', hcv'⟩ := hne_zero _ hnz
    rw [ofMask_and5, ofMask_adjImg5, ofMask_and5, ofMask_toMask, ofMask_toMask,
      ofMask_erase5, ofMask_toMask] at hcv'
    obtain ⟨himg, her⟩ := Finset.mem_inter.mp hcv'
    obtain ⟨cw', hcw', hadj'⟩ := mem_adjImage.mp himg
    obtain ⟨hcwM', hcwL'⟩ := Finset.mem_inter.mp hcw'
    obtain ⟨hcv_ne', hcvS'⟩ := Finset.mem_erase.mp her
    obtain ⟨cw, hcwM, rfl⟩ := Finset.mem_image.mp hcwM'
    obtain ⟨cw2, hcw2L, heq2⟩ := Finset.mem_image.mp hcwL'
    have hcwL : cw ∈ Lw := by rwa [hinj heq2] at hcw2L
    obtain ⟨cv, hcvS, rfl⟩ := Finset.mem_image.mp hcvS'
    refine ⟨x + a, hx, cw, Finset.mem_inter.mpr ⟨hcwM, hcwL⟩, cv, hcvS, ?_, ?_⟩
    · intro heq; apply hcv_ne'; rw [heq, add_sub_cancel_right]
    · exact (adj_C5_sub_shift a cw cv).mp hadj'
  rcases hhit with h0hit | hbhit
  · exact hlift 0 (by rwa [h0a]) h0hit
  · exact hlift b' (by rwa [hba]) hbhit

/-- Pairs `(r1, r2)` of `StrongRow` bitmasks that fail `adjImage (r1 ∩ nonAdjSet 0) ∩ (r2 \ {zv}) ≠ ∅`. -/
def badPairs0 (zv : Fin 5) : List (Fin 32 × Fin 32) :=
  match zv with
  | 0 => [(26, 11), (22, 21)]
  | 1 => [(26, 11), (11, 11), (22, 21), (22, 22), (22, 23), (27, 11)]
  | 2 => [(26, 13), (26, 11), (26, 15), (11, 13), (22, 21), (27, 13)]
  | 3 => [(26, 11), (21, 13), (22, 13), (22, 21), (22, 29), (23, 13)]
  | 4 => [(26, 26), (26, 11), (26, 27), (21, 21), (22, 21), (23, 21)]

lemma badPairs0_complete :
    (List.finRange 5).all (fun zv =>
      strongRowMasks.all (fun r1 =>
        strongRowMasks.all (fun r2 =>
          ((and5 (adjImg5 (and5 r1 13)) (erase5 r2 zv)).val != 0) ||
          ((r1, r2) ∈ badPairs0 zv)))) = true := by
  decide

lemma badPairs0_no_triple :
    (List.finRange 5).all (fun zv =>
      (badPairs0 zv).all (fun p1 =>
        (badPairs0 zv).all (fun p2 =>
          !(or5 p1.1 p2.1 == 31 && or5 p1.2 p2.2 == 31) ||
          (badPairs0 zv).all (fun p3 =>
            !(4 ≤ pop5 (or5 p1.1 p3.1) && 4 ≤ pop5 (or5 p2.1 p3.1) &&
              4 ≤ pop5 (or5 p1.2 p3.2) && 4 ≤ pop5 (or5 p2.2 p3.2)))))) = true := by
  decide

lemma badPairs0_no_all5 :
    (badPairs0 0).all (fun p0 =>
      (badPairs0 1).all (fun p1 =>
        !(or5 p0.1 p1.1 == 31 && or5 p0.2 p1.2 == 31) ||
        (badPairs0 2).all (fun p2 =>
          !(or5 p1.1 p2.1 == 31 && or5 p1.2 p2.2 == 31 &&
            4 ≤ pop5 (or5 p0.1 p2.1) && 4 ≤ pop5 (or5 p0.2 p2.2)) ||
          (badPairs0 3).all (fun p3 =>
            !(or5 p2.1 p3.1 == 31 && or5 p2.2 p3.2 == 31 &&
              4 ≤ pop5 (or5 p0.1 p3.1) && 4 ≤ pop5 (or5 p0.2 p3.2) &&
              4 ≤ pop5 (or5 p1.1 p3.1) && 4 ≤ pop5 (or5 p1.2 p3.2)) ||
            (badPairs0 4).all (fun p4 =>
              !(or5 p3.1 p4.1 == 31 && or5 p3.2 p4.2 == 31 &&
                or5 p4.1 p0.1 == 31 && or5 p4.2 p0.2 == 31 &&
                4 ≤ pop5 (or5 p1.1 p4.1) && 4 ≤ pop5 (or5 p1.2 p4.2) &&
                4 ≤ pop5 (or5 p2.1 p4.1) && 4 ≤ pop5 (or5 p2.2 p4.2))))))) = true := by
  decide

/-- Helper: if `(r1, r2)` is a `StrongPath` pair failing `c = 0` at `zv`, then `(toMask r1, toMask r2) ∈ badPairs0 zv`. -/
lemma mem_badPairs0_of_fail {r1 r2 : Finset (Fin 5)} (hr1 : StrongRow r1) (hr2 : StrongRow r2)
    (zv : Fin 5)
    (hfail : ¬ ∃ cw ∈ r1 ∩ nonAdjSet 0, ∃ cv ∈ r2, cv ≠ zv ∧ (cycleGraph 5).Adj cw cv) :
    (toMask r1, toMask r2) ∈ badPairs0 zv := by
  have h1 := toMask_mem_strongRowMasks hr1
  have h2 := toMask_mem_strongRowMasks hr2
  have hc := List.all_eq_true.mp badPairs0_complete zv (List.mem_finRange zv)
  have hc1 := List.all_eq_true.mp hc (toMask r1) h1
  have hc2 := List.all_eq_true.mp hc1 (toMask r2) h2
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hc2
  rcases hc2 with hnz | hmem
  · exfalso
    have hex : ∃ y : Fin 5, bitMem (and5 (adjImg5 (and5 (toMask r1) 13)) (erase5 (toMask r2) zv)) y = true := by
      revert hnz; generalize and5 (adjImg5 (and5 (toMask r1) 13)) (erase5 (toMask r2) zv) = m
      revert m; decide
    obtain ⟨cv, hcv⟩ := hex
    have hcv' : cv ∈ ofMask (and5 (adjImg5 (and5 (toMask r1) 13)) (erase5 (toMask r2) zv)) :=
      mem_ofMask.mpr hcv
    rw [ofMask_and5, ofMask_adjImg5, ofMask_and5, ofMask_toMask,
      show ofMask (13 : Fin 32) = nonAdjSet 0 from ofMask_nonAdjMask 0,
      ofMask_erase5, ofMask_toMask] at hcv'
    obtain ⟨himg, her⟩ := Finset.mem_inter.mp hcv'
    obtain ⟨cw, hcw, hadj⟩ := mem_adjImage.mp himg
    obtain ⟨hne, hcv2⟩ := Finset.mem_erase.mp her
    exact hfail ⟨cw, hcw, cv, hcv2, hne, hadj⟩
  · exact hmem

/-- **Universal 2-Exit Hub Lemma (Fixed `zv`):** For any `StrongPath` `Mw, Mv`, any `c, zv : Fin 5`,
and any `A ⊆ Fin 5` with `3 ≤ A.card`, some `x ∈ A` admits `cw ∈ Mw x ∩ nonAdjSet c` and
`cv ∈ Mv x \ {zv}` adjacent in `C_5`. -/
theorem strongPath_two_exits_triple {Mw Mv : Fin 5 → Finset (Fin 5)}
    (hMw : StrongPath Mw) (hMv : StrongPath Mv) (c zv : Fin 5)
    {A : Finset (Fin 5)} (hA : 3 ≤ A.card) :
    ∃ x ∈ A, ∃ cw ∈ Mw x ∩ nonAdjSet c, ∃ cv ∈ Mv x, cv ≠ zv ∧ (cycleGraph 5).Adj cw cv := by
  -- Shift by `-c` so `c` becomes `0`
  let Mw' : Fin 5 → Finset (Fin 5) := fun x => (Mw (x + c)).image (· - c)
  let Mv' : Fin 5 → Finset (Fin 5) := fun x => (Mv (x + c)).image (· - c)
  let A' : Finset (Fin 5) := A.image (· - c)
  let zv' : Fin 5 := zv - c
  have hinj : Function.Injective (fun x : Fin 5 => x - c) := fun x y h => by
    simpa using congrArg (· + c) h
  have hMw' : StrongPath Mw' := strongPath_shift hMw c
  have hMv' : StrongPath Mv' := strongPath_shift hMv c
  have hA' : 3 ≤ A'.card := by rwa [Finset.card_image_of_injective _ hinj]
  suffices ∃ x' ∈ A', ∃ cw' ∈ Mw' x' ∩ nonAdjSet 0,
      ∃ cv' ∈ Mv' x', cv' ≠ zv' ∧ (cycleGraph 5).Adj cw' cv' by
    obtain ⟨x', hx', cw', hcw', cv', hcv', hne', hadj'⟩ := this
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hx'
    have hxc : x - c + c = x := sub_add_cancel x c
    obtain ⟨hcwM, hcw0⟩ := Finset.mem_inter.mp hcw'
    obtain ⟨cw, hcwMw, rfl⟩ := Finset.mem_image.mp hcwM
    rw [hxc] at hcwMw
    obtain ⟨cv, hcvMv, rfl⟩ := Finset.mem_image.mp hcv'
    rw [hxc] at hcvMv
    refine ⟨x, hxA, cw, Finset.mem_inter.mpr ⟨hcwMw, ?_⟩, cv, hcvMv,
      fun h => hne' (by rw [h]), (adj_C5_sub_shift c cw cv).mp hadj'⟩
    rw [mem_nonAdjSet] at hcw0 ⊢
    have h := (adj_C5_sub_shift c c cw).not.mp (by rwa [sub_self])
    exact h
  by_contra hnone
  push Not at hnone
  obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_pair_of_card_ge_three hA'
  have hne_ab : a ≠ b := (cycleGraph 5).ne_of_adj hab
  have hrem : 1 ≤ (A' \ {a, b}).card := by
    have h1 := Finset.card_sdiff_add_card_inter A' {a, b}
    have h2 : (A' ∩ {a, b}).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [Finset.card_pair hne_ab])
    omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hrem
  obtain ⟨hdA', hdnot⟩ := Finset.mem_sdiff.mp hd
  have hda : a ≠ d := fun h => hdnot (by simp [h])
  have hdb : b ≠ d := fun h => hdnot (by simp [h])
  have hpa : (toMask (Mw' a), toMask (Mv' a)) ∈ badPairs0 zv' :=
    mem_badPairs0_of_fail (hMw'.1 a) (hMv'.1 a) zv' (fun ⟨cw, hcw, cv, hcv, hne, hadj⟩ =>
      hnone a ha cw hcw cv hcv hne hadj)
  have hpb : (toMask (Mw' b), toMask (Mv' b)) ∈ badPairs0 zv' :=
    mem_badPairs0_of_fail (hMw'.1 b) (hMv'.1 b) zv' (fun ⟨cw, hcw, cv, hcv, hne, hadj⟩ =>
      hnone b hb cw hcw cv hcv hne hadj)
  have hpd : (toMask (Mw' d), toMask (Mv' d)) ∈ badPairs0 zv' :=
    mem_badPairs0_of_fail (hMw'.1 d) (hMv'.1 d) zv' (fun ⟨cw, hcw, cv, hcv, hne, hadj⟩ =>
      hnone d hdA' cw hcw cv hcv hne hadj)
  have hc := List.all_eq_true.mp badPairs0_no_triple zv' (List.mem_finRange zv')
  have hc1 := List.all_eq_true.mp hc _ hpa
  have hc2 := List.all_eq_true.mp hc1 _ hpb
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne] at hc2
  rcases hc2 with (h1 | h2) | hc3
  · exact h1 (by rw [← toMask_union, hMw'.2.2 a b hab, toMask_univ])
  · exact h2 (by rw [← toMask_union, hMv'.2.2 a b hab, toMask_univ])
  · have hc4 := List.all_eq_true.mp hc3 _ hpd
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hc4
    have h1 : 4 ≤ pop5 (or5 (toMask (Mw' a)) (toMask (Mw' d))) := by
      rw [← toMask_union, ← card_eq_pop5]; exact hMw'.2.1 a d hda
    have h2 : 4 ≤ pop5 (or5 (toMask (Mw' b)) (toMask (Mw' d))) := by
      rw [← toMask_union, ← card_eq_pop5]; exact hMw'.2.1 b d hdb
    have h3 : 4 ≤ pop5 (or5 (toMask (Mv' a)) (toMask (Mv' d))) := by
      rw [← toMask_union, ← card_eq_pop5]; exact hMv'.2.1 a d hda
    have h4 : 4 ≤ pop5 (or5 (toMask (Mv' b)) (toMask (Mv' d))) := by
      rw [← toMask_union, ← card_eq_pop5]; exact hMv'.2.1 b d hdb
    omega

/-- Corollary of `strongPath_two_exits_triple`: replacing `nonAdjSet c` with `Finset.univ.erase fw`
(since `nonAdjSet (fw + 1) ⊆ Finset.univ.erase fw`). -/
theorem strongPath_two_exits_erase_triple {Mw Mv : Fin 5 → Finset (Fin 5)}
    (hMw : StrongPath Mw) (hMv : StrongPath Mv) (fw zv : Fin 5)
    {A : Finset (Fin 5)} (hA : 3 ≤ A.card) :
    ∃ x ∈ A, ∃ cw ∈ Mw x, cw ≠ fw ∧ ∃ cv ∈ Mv x, cv ≠ zv ∧ (cycleGraph 5).Adj cw cv := by
  obtain ⟨x, hx, cw, hcw, cv, hcv, hne, hadj⟩ :=
    strongPath_two_exits_triple hMw hMv (fw + 1) zv hA
  obtain ⟨hcwM, hcwNA⟩ := Finset.mem_inter.mp hcw
  have hcw_ne : cw ≠ fw := by
    intro h; subst h
    rw [mem_nonAdjSet] at hcwNA
    have hsucc : ∀ x : Fin 5, (cycleGraph 5).Adj (x + 1) x := by decide
    exact hcwNA (hsucc cw)
  exact ⟨x, hx, cw, hcwM, hcw_ne, cv, hcv, hne, hadj⟩

/-- **Universal 2-Exit Hub Lemma (Self `zv = x`):** For any `StrongPath` `Mw, Mv` and any `c : Fin 5`,
there exists `x : Fin 5` admitting `cw ∈ Mw x ∩ nonAdjSet c` and `cv ∈ Mv x \ {x}` adjacent in `C_5`. -/
theorem strongPath_two_exits_self_zv {Mw Mv : Fin 5 → Finset (Fin 5)}
    (hMw : StrongPath Mw) (hMv : StrongPath Mv) (c : Fin 5) :
    ∃ x : Fin 5, ∃ cw ∈ Mw x ∩ nonAdjSet c, ∃ cv ∈ Mv x, cv ≠ x ∧ (cycleGraph 5).Adj cw cv := by
  let Mw' : Fin 5 → Finset (Fin 5) := fun x => (Mw (x + c)).image (· - c)
  let Mv' : Fin 5 → Finset (Fin 5) := fun x => (Mv (x + c)).image (· - c)
  have hMw' : StrongPath Mw' := strongPath_shift hMw c
  have hMv' : StrongPath Mv' := strongPath_shift hMv c
  suffices ∃ x' : Fin 5, ∃ cw' ∈ Mw' x' ∩ nonAdjSet 0,
      ∃ cv' ∈ Mv' x', cv' ≠ x' ∧ (cycleGraph 5).Adj cw' cv' by
    obtain ⟨x', cw', hcw', cv', hcv', hne', hadj'⟩ := this
    obtain ⟨hcwM, hcw0⟩ := Finset.mem_inter.mp hcw'
    obtain ⟨cw, hcwMw, rfl⟩ := Finset.mem_image.mp hcwM
    obtain ⟨cv, hcvMv, rfl⟩ := Finset.mem_image.mp hcv'
    refine ⟨x' + c, cw, Finset.mem_inter.mpr ⟨hcwMw, ?_⟩, cv, hcvMv, ?_,
      (adj_C5_sub_shift c cw cv).mp hadj'⟩
    · rw [mem_nonAdjSet] at hcw0 ⊢
      exact (adj_C5_sub_shift c c cw).not.mp (by rwa [sub_self])
    · intro h; apply hne'; rw [h, add_sub_cancel_right]
  by_contra hnone
  push Not at hnone
  have hp : ∀ x : Fin 5, (toMask (Mw' x), toMask (Mv' x)) ∈ badPairs0 x := fun x =>
    mem_badPairs0_of_fail (hMw'.1 x) (hMv'.1 x) x (fun ⟨cw, hcw, cv, hcv, hne, hadj⟩ =>
      hnone x cw hcw cv hcv hne hadj)
  have huw : ∀ a b : Fin 5, (cycleGraph 5).Adj a b →
      or5 (toMask (Mw' a)) (toMask (Mw' b)) = 31 := fun a b hab => by
    rw [← toMask_union, hMw'.2.2 a b hab, toMask_univ]
  have huv : ∀ a b : Fin 5, (cycleGraph 5).Adj a b →
      or5 (toMask (Mv' a)) (toMask (Mv' b)) = 31 := fun a b hab => by
    rw [← toMask_union, hMv'.2.2 a b hab, toMask_univ]
  have h4w : ∀ a b : Fin 5, a ≠ b →
      4 ≤ pop5 (or5 (toMask (Mw' a)) (toMask (Mw' b))) := fun a b hab => by
    rw [← toMask_union, ← card_eq_pop5]; exact hMw'.2.1 a b hab
  have h4v : ∀ a b : Fin 5, a ≠ b →
      4 ≤ pop5 (or5 (toMask (Mv' a)) (toMask (Mv' b))) := fun a b hab => by
    rw [← toMask_union, ← card_eq_pop5]; exact hMv'.2.1 a b hab
  have h01 : (cycleGraph 5).Adj 0 1 := by decide
  have h12 : (cycleGraph 5).Adj 1 2 := by decide
  have h23 : (cycleGraph 5).Adj 2 3 := by decide
  have h34 : (cycleGraph 5).Adj 3 4 := by decide
  have h40 : (cycleGraph 5).Adj 4 0 := by decide
  have hc0 := List.all_eq_true.mp badPairs0_no_all5 _ (hp 0)
  have hc1 := List.all_eq_true.mp hc0 _ (hp 1)
  have h_01 : (or5 (toMask (Mw' 0)) (toMask (Mw' 1)) == 31 &&
      or5 (toMask (Mv' 0)) (toMask (Mv' 1)) == 31) = true := by
    simp [huw 0 1 h01, huv 0 1 h01]
  rw [h_01, Bool.not_true, Bool.false_or] at hc1
  have hc2 := List.all_eq_true.mp hc1 _ (hp 2)
  have h_12 : (or5 (toMask (Mw' 1)) (toMask (Mw' 2)) == 31 &&
      or5 (toMask (Mv' 1)) (toMask (Mv' 2)) == 31 &&
      decide (4 ≤ pop5 (or5 (toMask (Mw' 0)) (toMask (Mw' 2)))) &&
      decide (4 ≤ pop5 (or5 (toMask (Mv' 0)) (toMask (Mv' 2))))) = true := by
    simp [huw 1 2 h12, huv 1 2 h12, h4w 0 2 (by decide), h4v 0 2 (by decide)]
  rw [h_12, Bool.not_true, Bool.false_or] at hc2
  have hc3 := List.all_eq_true.mp hc2 _ (hp 3)
  have h_23 : (or5 (toMask (Mw' 2)) (toMask (Mw' 3)) == 31 &&
      or5 (toMask (Mv' 2)) (toMask (Mv' 3)) == 31 &&
      decide (4 ≤ pop5 (or5 (toMask (Mw' 0)) (toMask (Mw' 3)))) &&
      decide (4 ≤ pop5 (or5 (toMask (Mv' 0)) (toMask (Mv' 3)))) &&
      decide (4 ≤ pop5 (or5 (toMask (Mw' 1)) (toMask (Mw' 3)))) &&
      decide (4 ≤ pop5 (or5 (toMask (Mv' 1)) (toMask (Mv' 3))))) = true := by
    simp [huw 2 3 h23, huv 2 3 h23, h4w 0 3 (by decide), h4v 0 3 (by decide),
      h4w 1 3 (by decide), h4v 1 3 (by decide)]
  rw [h_23, Bool.not_true, Bool.false_or] at hc3
  have hc4 := List.all_eq_true.mp hc3 _ (hp 4)
  have h_34 : (or5 (toMask (Mw' 3)) (toMask (Mw' 4)) == 31 &&
      or5 (toMask (Mv' 3)) (toMask (Mv' 4)) == 31 &&
      or5 (toMask (Mw' 4)) (toMask (Mw' 0)) == 31 &&
      or5 (toMask (Mv' 4)) (toMask (Mv' 0)) == 31 &&
      decide (4 ≤ pop5 (or5 (toMask (Mw' 1)) (toMask (Mw' 4)))) &&
      decide (4 ≤ pop5 (or5 (toMask (Mv' 1)) (toMask (Mv' 4)))) &&
      decide (4 ≤ pop5 (or5 (toMask (Mw' 2)) (toMask (Mw' 4)))) &&
      decide (4 ≤ pop5 (or5 (toMask (Mv' 2)) (toMask (Mv' 4))))) = true := by
    simp [huw 3 4 h34, huv 3 4 h34, huw 4 0 h40, huv 4 0 h40,
      h4w 1 4 (by decide), h4v 1 4 (by decide), h4w 2 4 (by decide), h4v 2 4 (by decide)]
  rw [h_34] at hc4
  simp at hc4

/-- Corollary for H4-B1 with `r -(2)- w` (symmetric to `r -(2)- v` by swapping `Mw, Mv`!). -/
theorem strongPath_two_exits_self_fw {Mw Mv : Fin 5 → Finset (Fin 5)}
    (hMw : StrongPath Mw) (hMv : StrongPath Mv) (zv : Fin 5) :
    ∃ x : Fin 5, ∃ cw ∈ Mw x, cw ≠ x ∧ ∃ cv ∈ Mv x, cv ≠ zv ∧ (cycleGraph 5).Adj cw cv := by
  obtain ⟨x, cv, hcv, cw, hcw, hne, hadj⟩ :=
    strongPath_two_exits_self_zv hMv hMw (zv + 1)
  obtain ⟨hcvM, hcvNA⟩ := Finset.mem_inter.mp hcv
  have hcv_ne : cv ≠ zv := by
    intro h; subst h
    rw [mem_nonAdjSet] at hcvNA
    have hsucc : ∀ x : Fin 5, (cycleGraph 5).Adj (x + 1) x := by decide
    exact hcvNA (hsucc cv)
  exact ⟨x, cw, hcw, hne, cv, hcvM, hcv_ne, hadj.symm⟩

/-- **Same-Exit Pair Lemma (for H5.1b, H5.2A-2, H5.2B-2):**
For any two `StrongPath` matrices `M1, M2`:
1. `(M1 a ∩ M2 a)` is nonempty for every `a`.
2. `Finset.univ.biUnion (fun a => M1 a ∩ M2 a) = Finset.univ`.
3. For any `4 ≤ A.card`, `3 ≤ (A.biUnion (fun a => M1 a ∩ M2 a)).card`
   (hence `4 ≤ (adjImage (A.biUnion (fun a => M1 a ∩ M2 a))).card`!). -/
lemma strongPath_inter_nonempty {M1 M2 : Fin 5 → Finset (Fin 5)}
    (h1 : StrongPath M1) (h2 : StrongPath M2) (a : Fin 5) :
    1 ≤ (M1 a ∩ M2 a).card := by
  have c1 := strongPath_card_ge_three h1 a
  have c2 := strongPath_card_ge_three h2 a
  have := card_inter_ge (A := M1 a) (B := M2 a); omega

lemma strongPath_inter_biUnion_univ {M1 M2 : Fin 5 → Finset (Fin 5)}
    (h1 : StrongPath M1) (h2 : StrongPath M2) :
    Finset.univ.biUnion (fun a => M1 a ∩ M2 a) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro c
  let S1 := Finset.univ.filter (fun a : Fin 5 => c ∉ M1 a)
  let S2 := Finset.univ.filter (fun a : Fin 5 => c ∉ M2 a)
  have hS1 : S1.card ≤ 2 := card_indep_C5_le_two fun a ha b hb hab => by
    have hca : c ∉ M1 a := (Finset.mem_filter.mp ha).2
    have hcb : c ∉ M1 b := (Finset.mem_filter.mp hb).2
    have hmem : c ∈ M1 a ∪ M1 b := by rw [h1.2.2 a b hab]; exact Finset.mem_univ c
    rcases Finset.mem_union.mp hmem with h | h
    · exact hca h
    · exact hcb h
  have hS2 : S2.card ≤ 2 := card_indep_C5_le_two fun a ha b hb hab => by
    have hca : c ∉ M2 a := (Finset.mem_filter.mp ha).2
    have hcb : c ∉ M2 b := (Finset.mem_filter.mp hb).2
    have hmem : c ∈ M2 a ∪ M2 b := by rw [h2.2.2 a b hab]; exact Finset.mem_univ c
    rcases Finset.mem_union.mp hmem with h | h
    · exact hca h
    · exact hcb h
  have hlt : (S1 ∪ S2).card < 5 := lt_of_le_of_lt (Finset.card_union_le S1 S2) (by omega)
  have hne : (Finset.univ \ (S1 ∪ S2)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
    have : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    omega
  obtain ⟨a, ha⟩ := hne
  have ha_not : a ∉ S1 ∪ S2 := (Finset.mem_sdiff.mp ha).2
  have ha1 : c ∈ M1 a := by
    by_contra h; exact ha_not (Finset.mem_union_left S2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))
  have ha2 : c ∈ M2 a := by
    by_contra h; exact ha_not (Finset.mem_union_right S1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_inter.mpr ⟨ha1, ha2⟩⟩

lemma strongPath_inter_biUnion_ge_three {M1 M2 : Fin 5 → Finset (Fin 5)}
    (h1 : StrongPath M1) (h2 : StrongPath M2) {A : Finset (Fin 5)} (hA : 4 ≤ A.card) :
    3 ≤ (A.biUnion (fun a => M1 a ∩ M2 a)).card := by
  set U := A.biUnion (fun a => M1 a ∩ M2 a)
  by_contra hlt
  have hcompl : 3 ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]
    have : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    omega
  -- Pick 3 distinct missing colours c1, c2, c3 ∉ U
  obtain ⟨c1, hc1, c2, hc2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ U).card)
  have hrem : 1 ≤ ((Finset.univ \ U) \ {c1, c2}).card := by
    have ha := Finset.card_sdiff_add_card_inter (Finset.univ \ U) {c1, c2}
    have hb : ((Finset.univ \ U) ∩ {c1, c2}).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [Finset.card_pair h12])
    omega
  obtain ⟨c3, hc3⟩ := Finset.card_pos.mp hrem
  have hc3U : c3 ∈ Finset.univ \ U := (Finset.mem_sdiff.mp hc3).1
  have h13 : c1 ≠ c3 := fun h => (Finset.mem_sdiff.mp hc3).2 (by simp [h])
  have h23 : c2 ≠ c3 := fun h => (Finset.mem_sdiff.mp hc3).2 (by simp [h])
  -- Each missing colour c forces A = S1(c) ∪ S2(c) where both are independent sets of size 2 in A!
  -- Moreover, a 4-element subset A of C_5 induces P_4, which has a UNIQUE partition into two
  -- independent sets of size 2! Let's show that any two distinct missing colours c, c' CANNOT
  -- share the same S1 (otherwise for a ≠ b in S1, M1 a ∪ M1 b misses {c, c'}, size ≤ 3!).
  have hmiss : ∀ c ∈ Finset.univ \ U,
      ∃ S1 : Finset (Fin 5), S1 ⊆ A ∧ S1.card = 2 ∧
        (∀ a ∈ S1, c ∉ M1 a) ∧ (∀ a ∈ A \ S1, c ∉ M2 a) ∧
        (∀ a ∈ S1, ∀ b ∈ S1, ¬ (cycleGraph 5).Adj a b) ∧
        (∀ a ∈ A \ S1, ∀ b ∈ A \ S1, ¬ (cycleGraph 5).Adj a b) := by
    intro c hc
    have hcU : c ∉ U := (Finset.mem_sdiff.mp hc).2
    let S1 := A.filter (fun a => c ∉ M1 a)
    let S2 := A.filter (fun a => c ∉ M2 a)
    have hS1_ind : ∀ a ∈ S1, ∀ b ∈ S1, ¬ (cycleGraph 5).Adj a b := fun a ha b hb hab => by
      have hmem : c ∈ M1 a ∪ M1 b := by rw [h1.2.2 a b hab]; exact Finset.mem_univ c
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.mem_filter.mp ha).2 h
      · exact (Finset.mem_filter.mp hb).2 h
    have hS2_ind : ∀ a ∈ S2, ∀ b ∈ S2, ¬ (cycleGraph 5).Adj a b := fun a ha b hb hab => by
      have hmem : c ∈ M2 a ∪ M2 b := by rw [h2.2.2 a b hab]; exact Finset.mem_univ c
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.mem_filter.mp ha).2 h
      · exact (Finset.mem_filter.mp hb).2 h
    have hcov : A ⊆ S1 ∪ S2 := by
      intro a ha
      by_cases h1a : c ∈ M1 a
      · have h2a : c ∉ M2 a := fun h2a =>
          hcU (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_inter.mpr ⟨h1a, h2a⟩⟩)
        exact Finset.mem_union_right S1 (Finset.mem_filter.mpr ⟨ha, h2a⟩)
      · exact Finset.mem_union_left S2 (Finset.mem_filter.mpr ⟨ha, h1a⟩)
    have hS1_le : S1.card ≤ 2 := card_indep_C5_le_two hS1_ind
    have hS2_le : S2.card ≤ 2 := card_indep_C5_le_two hS2_ind
    have hA_le : A.card ≤ S1.card + S2.card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le S1 S2)
    have hS1_eq : S1.card = 2 := by omega
    have hS2_eq : S2.card = 2 := by omega
    have hsub : A \ S1 ⊆ S2 := fun a ha => by
      obtain ⟨haA, ha1⟩ := Finset.mem_sdiff.mp ha
      rcases Finset.mem_union.mp (hcov haA) with h | h
      · exact absurd h ha1
      · exact h
    exact ⟨S1, Finset.filter_subset _ A, hS1_eq,
      fun a ha => (Finset.mem_filter.mp ha).2,
      fun a ha => (Finset.mem_filter.mp (hsub ha)).2,
      hS1_ind, fun a ha b hb => hS2_ind a (hsub ha) b (hsub hb)⟩
  -- Moreover, in Fin 5, any 4-element set A has at most 2 independent subsets S of size 2
  -- whose complement A \ S is ALSO independent!
  have huniq_part : ∀ (S1 S2 S3 : Finset (Fin 5)),
      S1 ⊆ A → S1.card = 2 →
      (∀ a ∈ S1, ∀ b ∈ S1, ¬ (cycleGraph 5).Adj a b) →
      (∀ a ∈ A \ S1, ∀ b ∈ A \ S1, ¬ (cycleGraph 5).Adj a b) →
      S2 ⊆ A → S2.card = 2 →
      (∀ a ∈ S2, ∀ b ∈ S2, ¬ (cycleGraph 5).Adj a b) →
      (∀ a ∈ A \ S2, ∀ b ∈ A \ S2, ¬ (cycleGraph 5).Adj a b) →
      S3 ⊆ A → S3.card = 2 →
      (∀ a ∈ S3, ∀ b ∈ S3, ¬ (cycleGraph 5).Adj a b) →
      (∀ a ∈ A \ S3, ∀ b ∈ A \ S3, ¬ (cycleGraph 5).Adj a b) →
      S1 = S2 ∨ S1 = S3 ∨ S2 = S3 := by
    intro S1 S2 S3
    -- Reduce to Fin 32 check: for a given 4-set A (only 5 of them!), at most 2 bipartition halves!
    have hcount : ∀ (mA : Fin 32), 4 ≤ pop5 mA →
        ((List.finRange 32).filter (fun mS =>
          (and5 mS mA == mS) && (pop5 mS == 2) &&
          (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
            !(bitMem mS a && bitMem mS b) || !(decide ((cycleGraph 5).Adj a b)))) &&
          (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
            !(bitMem mA a && !bitMem mS a && bitMem mA b && !bitMem mS b) ||
              !(decide ((cycleGraph 5).Adj a b)))))).length ≤ 2 := by
      decide
    intro h1sub h1c h1i h1ci h2sub h2c h2i h2ci h3sub h3c h3i h3ci
    let good : Fin 32 → Bool := fun mS =>
      (and5 mS (toMask A) == mS) && (pop5 mS == 2) &&
      (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
        !(bitMem mS a && bitMem mS b) || !(decide ((cycleGraph 5).Adj a b)))) &&
      (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
        !(bitMem (toMask A) a && !bitMem mS a && bitMem (toMask A) b && !bitMem mS b) ||
          !(decide ((cycleGraph 5).Adj a b))))
    have hmk_good : ∀ (S : Finset (Fin 5)), S ⊆ A → S.card = 2 →
        (∀ a ∈ S, ∀ b ∈ S, ¬ (cycleGraph 5).Adj a b) →
        (∀ a ∈ A \ S, ∀ b ∈ A \ S, ¬ (cycleGraph 5).Adj a b) →
        good (toMask S) = true := by
      intro S hsub hc hi hci
      simp only [good, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
        true_implies, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Bool.not_eq_false']
      refine ⟨⟨⟨?_, by rwa [← card_eq_pop5]⟩, fun a b => ?_⟩, fun a b => ?_⟩
      · rw [← toMask_inter, Finset.inter_eq_left.mpr hsub]
      · by_cases h : bitMem (toMask S) a = true ∧ bitMem (toMask S) b = true
        · right; exact hi a ((bitMem_toMask S a).mp h.1) b ((bitMem_toMask S b).mp h.2)
        · left
          by_cases ha : bitMem (toMask S) a = true
          · right; exact Bool.eq_false_iff.mpr fun hb => h ⟨ha, hb⟩
          · left; exact Bool.eq_false_iff.mpr ha
      · by_cases h : a ∈ A \ S ∧ b ∈ A \ S
        · right; exact hci a h.1 b h.2
        · left
          by_cases haA : bitMem (toMask A) a = true
          · by_cases haS : bitMem (toMask S) a = false
            · by_cases hbA : bitMem (toMask A) b = true
              · right
                by_contra hbS
                have hbS' : bitMem (toMask S) b = false := by revert hbS; cases bitMem (toMask S) b <;> simp
                exact h ⟨Finset.mem_sdiff.mpr ⟨(bitMem_toMask A a).mp haA,
                    fun h' => by rw [(bitMem_toMask S a).mpr h'] at haS; cases haS⟩,
                  Finset.mem_sdiff.mpr ⟨(bitMem_toMask A b).mp hbA,
                    fun h' => by rw [(bitMem_toMask S b).mpr h'] at hbS'; cases hbS'⟩⟩
              · left; right; exact Bool.eq_false_iff.mpr hbA
            · left; left; right; revert haS; cases bitMem (toMask S) a <;> simp
          · left; left; left; exact Bool.eq_false_iff.mpr haA
    have hg1 := hmk_good S1 h1sub h1c h1i h1ci
    have hg2 := hmk_good S2 h2sub h2c h2i h2ci
    have hg3 := hmk_good S3 h3sub h3c h3i h3ci
    let L := (List.finRange 32).filter good
    have hL_le : L.length ≤ 2 := hcount (toMask A) (by rwa [← card_eq_pop5])
    have hm1 : toMask S1 ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _, hg1⟩
    have hm2 : toMask S2 ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _, hg2⟩
    have hm3 : toMask S3 ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _, hg3⟩
    have hfin_eq : toMask S1 = toMask S2 ∨ toMask S1 = toMask S3 ∨ toMask S2 = toMask S3 := by
      by_contra hne; push Not at hne
      have h3 : ({toMask S1, toMask S2, toMask S3} : Finset (Fin 32)).card ≤ L.toFinset.card :=
        Finset.card_le_card (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›)
      have h3eq : ({toMask S1, toMask S2, toMask S3} : Finset (Fin 32)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne.2.2]
        simp [hne.1, hne.2.1]
      have hle' := List.toFinset_card_le L
      omega
    rcases hfin_eq with h | h | h
    · left; rw [← ofMask_toMask S1, h, ofMask_toMask]
    · right; left; rw [← ofMask_toMask S1, h, ofMask_toMask]
    · right; right; rw [← ofMask_toMask S2, h, ofMask_toMask]
  obtain ⟨S1, h1s, h1c, h1m, _, h1i, h1ci⟩ := hmiss c1 hc1
  obtain ⟨S2, h2s, h2c, h2m, _, h2i, h2ci⟩ := hmiss c2 hc2
  obtain ⟨S3, h3s, h3c, h3m, _, h3i, h3ci⟩ := hmiss c3 hc3U
  have hdup : ∃ (S : Finset (Fin 5)) (ca cb : Fin 5),
      ca ≠ cb ∧ S.card = 2 ∧ (∀ a ∈ S, ca ∉ M1 a ∧ cb ∉ M1 a) := by
    rcases huniq_part S1 S2 S3 h1s h1c h1i h1ci h2s h2c h2i h2ci h3s h3c h3i h3ci with
      heq | heq | heq
    · exact ⟨S1, c1, c2, h12, h1c, fun a ha => ⟨h1m a ha, h2m a (heq ▸ ha)⟩⟩
    · exact ⟨S1, c1, c3, h13, h1c, fun a ha => ⟨h1m a ha, h3m a (heq ▸ ha)⟩⟩
    · exact ⟨S2, c2, c3, h23, h2c, fun a ha => ⟨h2m a ha, h3m a (heq ▸ ha)⟩⟩
  obtain ⟨S, ca, cb, hcab, hSc, hmiss2⟩ := hdup
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have h4 := h1.2.1 a b hab
  have hsub : M1 a ∪ M1 b ⊆ Finset.univ \ {ca, cb} := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · rcases Finset.mem_union.mp hx with h | h
      · exact (hmiss2 a ha).1 h
      · exact (hmiss2 b hb).1 h
    · rcases Finset.mem_union.mp hx with h | h
      · exact (hmiss2 a ha).2 h
      · exact (hmiss2 b hb).2 h
  have hle3 : (M1 a ∪ M1 b).card ≤ 3 := by
    calc (M1 a ∪ M1 b).card ≤ (Finset.univ \ ({ca, cb} : Finset (Fin 5))).card :=
        Finset.card_le_card hsub
      _ = 3 := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_pair hcab]; decide
  omega

/-- **3-Exit Hub Lemma (Topo 1, for H5.2B-2):**
For any `StrongPath` `M0, M1, M2, Mv`, any adjacent pair `a ~ b` in `C_5`, and ANY `za, zb : Fin 5`,
at least one of `(a, za)` or `(b, zb)` admits `y ∈ M0 x`, `cw ∈ M1 y ∩ M2 y`, `cv ∈ Mv x \ {z}`,
`Adj cw cv`. -/
theorem strongPath_three_exits_topo1 {M0 M1 M2 Mv : Fin 5 → Finset (Fin 5)}
    (hM0 : StrongPath M0) (hM1 : StrongPath M1) (hM2 : StrongPath M2) (hMv : StrongPath Mv)
    {a b : Fin 5} (hab : (cycleGraph 5).Adj a b) (za zb : Fin 5) :
    (∃ y ∈ M0 a, ∃ cw ∈ M1 y ∩ M2 y, ∃ cv ∈ Mv a, cv ≠ za ∧ (cycleGraph 5).Adj cw cv) ∨
    (∃ y ∈ M0 b, ∃ cw ∈ M1 y ∩ M2 y, ∃ cv ∈ Mv b, cv ≠ zb ∧ (cycleGraph 5).Adj cw cv) := by
  by_contra hboth
  push Not at hboth
  let U : Fin 5 → Finset (Fin 5) := fun x => (M0 x).biUnion (fun y => M1 y ∩ M2 y)
  have hunion : U a ∪ U b = Finset.univ := by
    have h1 : U a ∪ U b = (M0 a ∪ M0 b).biUnion (fun y => M1 y ∩ M2 y) := by
      ext c
      simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro (⟨y, hy, hc⟩ | ⟨y, hy, hc⟩)
        · exact ⟨y, Or.inl hy, hc⟩
        · exact ⟨y, Or.inr hy, hc⟩
      · rintro ⟨y, hya | hyb, hc⟩
        · exact Or.inl ⟨y, hya, hc⟩
        · exact Or.inr ⟨y, hyb, hc⟩
    rw [h1, hM0.2.2 a b hab]
    exact strongPath_inter_biUnion_univ hM1 hM2
  have hle2 : ∀ (x z : Fin 5),
      (∀ y ∈ M0 x, ∀ cw ∈ M1 y ∩ M2 y, ∀ cv ∈ Mv x, cv ≠ z → ¬ (cycleGraph 5).Adj cw cv) →
      (U x).card ≤ 2 := by
    intro x z hfail
    by_contra h3
    have h4 : 4 ≤ (adjImage (U x)).card := card_adj_image_ge_four (by omega)
    have h2 : 2 ≤ ((Mv x).erase z).card := by
      have := strongPath_card_ge_three hMv x
      have := card_erase_ge (A := Mv x) z; omega
    obtain ⟨cw, hcw, cv, hcv, hadj⟩ := exists_adj_between (by omega : 6 ≤ (adjImage (U x)).card + ((Mv x).erase z).card)
    obtain ⟨y, hy, hcwI⟩ := Finset.mem_biUnion.mp hcw
    obtain ⟨hne, hcvM⟩ := Finset.mem_erase.mp hcv
    exact hfail y hy cw hcwI cv hcvM hne hadj
  have ha2 := hle2 a za hboth.1
  have hb2 := hle2 b zb hboth.2
  have h5 : (U a ∪ U b).card = 5 := by rw [hunion]; decide
  have hle4 := le_trans (Finset.card_union_le (U a) (U b)) (by omega : (U a).card + (U b).card ≤ 4)
  omega

/-- **3-Exit Hub Lemma (Topo 2, for H5.2B-2):**
For any `StrongPath` `M0, Mw1, Mw2, Mv`, any adjacent pair `a ~ b` in `C_5`, and `za, zb : Fin 5`
with either `za = zb` or `(za = a ∧ zb = b)`, at least one of `(a, za)` or `(b, zb)` admits
`y ∈ M0 x`, `cw ∈ Mw1 x ∩ Mw2 y`, `cv ∈ Mv y \ {z}`, `Adj cw cv`. -/
theorem strongPath_three_exits_topo2 {M0 Mw1 Mw2 Mv : Fin 5 → Finset (Fin 5)}
    (hM0 : StrongPath M0) (hMw1 : StrongPath Mw1) (hMw2 : StrongPath Mw2) (hMv : StrongPath Mv)
    {a b : Fin 5} (hab : (cycleGraph 5).Adj a b) (za zb : Fin 5)
    (hz : za = zb ∨ (za = a ∧ zb = b)) :
    (∃ y ∈ M0 a, ∃ cw ∈ Mw1 a ∩ Mw2 y, ∃ cv ∈ Mv y, cv ≠ za ∧ (cycleGraph 5).Adj cw cv) ∨
    (∃ y ∈ M0 b, ∃ cw ∈ Mw1 b ∩ Mw2 y, ∃ cv ∈ Mv y, cv ≠ zb ∧ (cycleGraph 5).Adj cw cv) := by
  by_contra hboth
  push Not at hboth
  let Q : Fin 5 → Fin 5 → Finset (Fin 5) := fun z y =>
    Mw2 y ∩ adjImage ((Mv y).erase z)
  let UQ : Fin 5 → Fin 5 → Finset (Fin 5) := fun x z =>
    (M0 x).biUnion (Q z)
  have huniv : UQ a za ∪ UQ b zb = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro c
    -- Find p adjacent to c in C_5 with p ≠ za and p ≠ zb!
    have hp : ∃ p : Fin 5, (cycleGraph 5).Adj c p ∧ p ≠ za ∧ p ≠ zb := by
      rcases hz with rfl | ⟨hza, hzb⟩
      · have h2 : 2 ≤ (adjSet c).card := by rw [card_adjSet]
        have h1 : 1 ≤ ((adjSet c).erase za).card := by
          have := card_erase_ge (A := adjSet c) za; omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp h1
        obtain ⟨hne, hpa⟩ := Finset.mem_erase.mp hp
        exact ⟨p, mem_adjSet.mp hpa, hne, hne⟩
      · rw [hza, hzb]; exact exists_adj_avoiding_adj_pair c a b hab
    obtain ⟨p, hcp, hpza, hpzb⟩ := hp
    -- Independent sets S1 = {y | c ∉ Mw2 y} and S2 = {y | p ∉ Mv y} each have size ≤ 2!
    let S1 := Finset.univ.filter (fun y : Fin 5 => c ∉ Mw2 y)
    let S2 := Finset.univ.filter (fun y : Fin 5 => p ∉ Mv y)
    have hS1 : S1.card ≤ 2 := card_indep_C5_le_two fun x hx y hy hxy => by
      have hm : c ∈ Mw2 x ∪ Mw2 y := by rw [hMw2.2.2 x y hxy]; exact Finset.mem_univ c
      rcases Finset.mem_union.mp hm with h | h
      · exact (Finset.mem_filter.mp hx).2 h
      · exact (Finset.mem_filter.mp hy).2 h
    have hS2 : S2.card ≤ 2 := card_indep_C5_le_two fun x hx y hy hxy => by
      have hm : p ∈ Mv x ∪ Mv y := by rw [hMv.2.2 x y hxy]; exact Finset.mem_univ p
      rcases Finset.mem_union.mp hm with h | h
      · exact (Finset.mem_filter.mp hx).2 h
      · exact (Finset.mem_filter.mp hy).2 h
    have hne : (Finset.univ \ (S1 ∪ S2)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
      have : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
      have := Finset.card_union_le S1 S2
      omega
    obtain ⟨y, hy⟩ := hne
    have hynot : y ∉ S1 ∪ S2 := (Finset.mem_sdiff.mp hy).2
    have hcMw2 : c ∈ Mw2 y := by
      by_contra h; exact hynot (Finset.mem_union_left S2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
    have hpMv : p ∈ Mv y := by
      by_contra h; exact hynot (Finset.mem_union_right S1 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
    have hyM0 : y ∈ M0 a ∪ M0 b := by rw [hM0.2.2 a b hab]; exact Finset.mem_univ y
    rcases Finset.mem_union.mp hyM0 with hya | hyb
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨y, hya, Finset.mem_inter.mpr ⟨hcMw2, ?_⟩⟩)
      exact mem_adjImage.mpr ⟨p, Finset.mem_erase.mpr ⟨hpza, hpMv⟩, hcp.symm⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyb, Finset.mem_inter.mpr ⟨hcMw2, ?_⟩⟩)
      exact mem_adjImage.mpr ⟨p, Finset.mem_erase.mpr ⟨hpzb, hpMv⟩, hcp.symm⟩
  -- Both UQ a za and UQ b zb must be disjoint from Mw1 a and Mw1 b (each of size ≥ 3), so each ≤ 2!
  have hle2 : ∀ (x z : Fin 5),
      (∀ y ∈ M0 x, ∀ cw ∈ Mw1 x ∩ Mw2 y, ∀ cv ∈ Mv y, cv ≠ z → ¬ (cycleGraph 5).Adj cw cv) →
      (UQ x z).card ≤ 2 := by
    intro x z hfail
    have hdisj : Disjoint (UQ x z) (Mw1 x) := Finset.disjoint_left.mpr fun cw hcwU hcw1 => by
      obtain ⟨y, hy, hcwQ⟩ := Finset.mem_biUnion.mp hcwU
      obtain ⟨hcw2, himg⟩ := Finset.mem_inter.mp hcwQ
      obtain ⟨cv, hcvE, hadj⟩ := mem_adjImage.mp himg
      obtain ⟨hne, hcvM⟩ := Finset.mem_erase.mp hcvE
      exact hfail y hy cw (Finset.mem_inter.mpr ⟨hcw1, hcw2⟩) cv hcvM hne hadj.symm
    have hle5 : (UQ x z ∪ Mw1 x).card ≤ 5 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (UQ x z ∪ Mw1 x)
    rw [Finset.card_union_of_disjoint hdisj] at hle5
    have h3 := strongPath_card_ge_three hMw1 x
    omega
  have ha2 := hle2 a za hboth.1
  have hb2 := hle2 b zb hboth.2
  have h5 : (UQ a za ∪ UQ b zb).card = 5 := by rw [huniv]; decide
  have hle4 : (UQ a za ∪ UQ b zb).card ≤ 4 :=
    le_trans (Finset.card_union_le (UQ a za) (UQ b zb)) (by omega)
  omega

end PentagonThreeCycle
