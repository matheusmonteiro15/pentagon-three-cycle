module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Sharpness Constructions for Odd-Cycle Homomorphism MAD Thresholds

This module constructs an explicit unified family `barrierGraph k hk` on `Fin (6 * k - 2)` vertices
for every `k ≥ 1` (obtained from `K_4` by subdividing the three edges of a triangle into paths of
length `2 * k - 1`):

- For `k = 1`, `barrierGraph 1` is `K_4` (4 vertices, 6 edges, girth 3, `mad = 3`, no hom to `C_3`).
- For `k = 2`, `barrierGraph 2` is the famous 10-vertex, 12-edge graph `E_1` (`C_9` plus a central
  vertex adjacent to `0, 3, 6`), which is subcubic, has girth `5`, exact `mad = 12/5`, and admits
  no homomorphism to `C_5` — proving sharpness of Borodin–Hartke–Ivanova–Kostochka–West (2008).
- For every `k ≥ 1`, `barrierGraph k hk` is subcubic, has girth `≥ 2 * k + 1` (so odd girth
  `≥ 2 * k + 1`, and triangle-free for `k ≥ 2`), exact `mad = 6k / (3k - 1)` (proved uniformly
  via an exact integer fractional orientation), and admits no homomorphism to `cycleGraph (2 * k + 1)`.
-/

@[expose] public section

open SimpleGraph
open scoped Classical

namespace PentagonThreeCycle

/-! ### Cycle signed-displacement helpers -/

/-- Along any walk in `cycleGraph n` (`n ≥ 3`), there is an integer displacement `s` of the same
parity as the walk length with `|s| ≤ p.length` and `(n : ℤ) ∣ ((u.val : ℤ) + s - v.val)`. -/
lemma cycleGraph_walk_displacement {n : ℕ} (_hn : 3 ≤ n) {u v : Fin n}
    (p : (cycleGraph n).Walk u v) :
    ∃ s : ℤ, |s| ≤ p.length ∧ (s % 2 = (p.length : ℤ) % 2) ∧
      (n : ℤ) ∣ ((u.val : ℤ) + s - v.val) := by
  induction p with
  | nil =>
    refine ⟨0, by simp, by simp, ⟨0, by ring⟩⟩
  | @cons a b c hab q ih =>
    obtain ⟨s, hs_le, hs_par, ⟨t, ht⟩⟩ := ih
    have hab' : ((n : ℤ) ∣ ((b.val : ℤ) - a.val - 1)) ∨ ((n : ℤ) ∣ ((b.val : ℤ) - a.val + 1)) := by
      have hadj := (SimpleGraph.cycleGraph_adj' (n := n) (u := a) (v := b)).mp hab
      rcases hadj with h1 | h2
      · right
        rw [Fin.val_sub] at h1
        have ha : a.val < n := a.isLt
        have hb : b.val < n := b.isLt
        by_cases hle : b.val ≤ a.val
        · have hsub : n - b.val + a.val = n + (a.val - b.val) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : a.val - b.val < n)] at h1
          exact ⟨0, by omega⟩
        · rw [Nat.mod_eq_of_lt (by omega : n - b.val + a.val < n)] at h1
          exact ⟨1, by omega⟩
      · left
        rw [Fin.val_sub] at h2
        have ha : a.val < n := a.isLt
        have hb : b.val < n := b.isLt
        by_cases hle : a.val ≤ b.val
        · have hsub : n - a.val + b.val = n + (b.val - a.val) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : b.val - a.val < n)] at h2
          exact ⟨0, by omega⟩
        · rw [Nat.mod_eq_of_lt (by omega : n - a.val + b.val < n)] at h2
          exact ⟨-1, by omega⟩
    rcases hab' with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨s + 1, ?_, ?_, ⟨t - d, by linarith⟩⟩
      · simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        have := abs_add_le s 1; simp at this; omega
      · simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega
    · refine ⟨s - 1, ?_, ?_, ⟨t - d, by linarith⟩⟩
      · simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        have := abs_sub s 1; simp at this; omega
      · simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega

/-- No closed walk of odd length `< 2 * k + 1` exists in `cycleGraph (2 * k + 1)`. -/
lemma no_short_odd_closed_walk_cycleGraph {k : ℕ} (hk : 1 ≤ k) {a : Fin (2 * k + 1)}
    (p : (cycleGraph (2 * k + 1)).Walk a a) (hodd : p.length % 2 = 1)
    (hlt : p.length < 2 * k + 1) : False := by
  obtain ⟨s, hs_le, hs_par, ⟨q, hq0⟩⟩ := cycleGraph_walk_displacement (by omega) p
  have hq : s = (2 * (k : ℤ) + 1) * q := by push_cast at hq0; linarith
  have hs_odd : s % 2 = 1 := by omega
  have hs_ne0 : s ≠ 0 := by intro h; rw [h] at hs_odd; norm_num at hs_odd
  have hs_lt : |s| < 2 * (k : ℤ) + 1 := by omega
  have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hs_ne0 hq
  have hge : 2 * (k : ℤ) + 1 ≤ |s| := by
    rw [hq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * (k : ℤ) + 1)]
    have hq1 : 1 ≤ |q| := by
      rcases lt_or_gt_of_ne hq_ne with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    nlinarith
  omega

/-! ### Explicit Barrier Graph Family `barrierGraph k hk` on `Fin (6 * k - 2)` -/

/-- Adjacency predicate for `barrierGraph k hk` on `Fin (6 * k - 2)`:
vertices `0, ..., 6k - 4` form the outer cycle `C_{6k - 3}` and vertex `6k - 3` is adjacent to
the three equally spaced vertices `0`, `2k - 1`, and `4k - 2`. -/
def barrierAdj (k : ℕ) (u v : Fin (6 * k - 2)) : Prop :=
  let M := 6 * k - 3
  let step := 2 * k - 1
  (u.val < M ∧ v.val < M ∧ ((u.val + 1) % M = v.val ∨ (v.val + 1) % M = u.val)) ∨
  (u.val = M ∧ v.val < M ∧ v.val % step = 0) ∨
  (v.val = M ∧ u.val < M ∧ u.val % step = 0)

instance (k : ℕ) : DecidableRel (barrierAdj k) := by
  intro u v; unfold barrierAdj; infer_instance

/-- The explicit `(6k - 2)`-vertex, `6k`-edge barrier graph `G_k` for `k ≥ 1`. -/
def barrierGraph (k : ℕ) (hk : 1 ≤ k) : SimpleGraph (Fin (6 * k - 2)) where
  Adj := barrierAdj k
  symm := ⟨fun u v h => by
    unfold barrierAdj at h ⊢
    rcases h with ⟨hu, hv, h1 | h2⟩ | ⟨hu, hv, hm⟩ | ⟨hv, hu, hm⟩
    · exact Or.inl ⟨hv, hu, Or.inr h1⟩
    · exact Or.inl ⟨hv, hu, Or.inl h2⟩
    · exact Or.inr (Or.inr ⟨hu, hv, hm⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, hm⟩)⟩
  loopless := ⟨fun u h => by
    unfold barrierAdj at h
    rcases h with ⟨hu, _, h1 | h1⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · have hM : 3 ≤ 6 * k - 3 := by omega
      by_cases hlast : u.val + 1 < 6 * k - 3
      · rw [Nat.mod_eq_of_lt hlast] at h1; omega
      · rw [show u.val + 1 = 6 * k - 3 by omega, Nat.mod_self] at h1; omega
    · have hM : 3 ≤ 6 * k - 3 := by omega
      by_cases hlast : u.val + 1 < 6 * k - 3
      · rw [Nat.mod_eq_of_lt hlast] at h1; omega
      · rw [show u.val + 1 = 6 * k - 3 by omega, Nat.mod_self] at h1; omega
    · omega
    · omega⟩

instance (k : ℕ) (hk : 1 ≤ k) : DecidableRel (barrierGraph k hk).Adj :=
  inferInstanceAs (DecidableRel (barrierAdj k))

/-- Helper: outer-cycle neighbours of `u < 6k - 3` are `(u + 1) % M` and `(u + M - 1) % M`. -/
lemma barrier_mod_prev {M a b : ℕ} (hM : 3 ≤ M) (ha : a < M) (hb : b < M) :
    (b + 1) % M = a ↔ b = (a + M - 1) % M := by
  constructor
  · intro h
    by_cases ha0 : a = 0
    · subst ha0
      have hb' : b + 1 = M := by
        by_cases hlt : b + 1 < M
        · rw [Nat.mod_eq_of_lt hlt] at h; omega
        · omega
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]; omega
    · have hb_lt : b + 1 < M := by
        by_contra hge
        have : b + 1 = M := by omega
        rw [this, Nat.mod_self] at h; omega
      rw [Nat.mod_eq_of_lt hb_lt] at h
      rw [show a + M - 1 = (a - 1) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a - 1 < M)]
      omega
  · intro h; subst h
    by_cases ha0 : a = 0
    · subst ha0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M),
        show M - 1 + 1 = M by omega, Nat.mod_self]
    · rw [show a + M - 1 = (a - 1) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a - 1 < M), show a - 1 + 1 = a by omega,
        Nat.mod_eq_of_lt ha]

/-- Helper: for `u < M` (`M = 6k - 3 ≥ 3`), `(u + 1) % M ≠ (u + M - 1) % M`. -/
lemma barrier_succ_ne_prev {M a : ℕ} (hM : 3 ≤ M) (ha : a < M) :
    (a + 1) % M ≠ (a + M - 1) % M := by
  intro h
  by_cases ha0 : a = 0
  · subst ha0
    rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < M),
      Nat.mod_eq_of_lt (by omega : M - 1 < M)] at h
    omega
  · by_cases hlast : a + 1 < M
    · rw [Nat.mod_eq_of_lt hlast, show a + M - 1 = (a - 1) + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - 1 < M)] at h
      omega
    · rw [show a + 1 = M by omega, Nat.mod_self, show a + M - 1 = (a - 1) + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - 1 < M)] at h
      omega

/-- Exact neighborFinset characterization of `barrierGraph k hk`! -/
lemma barrierGraph_neighborFinset_hub {k : ℕ} (hk : 1 ≤ k) :
    (barrierGraph k hk).neighborFinset ⟨6 * k - 3, by omega⟩ =
      {⟨0, by omega⟩, ⟨2 * k - 1, by omega⟩, ⟨4 * k - 2, by omega⟩} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  change barrierAdj k ⟨6 * k - 3, by omega⟩ v ↔ _
  unfold barrierAdj
  constructor
  · rintro (⟨h1, _, _⟩ | ⟨_, hv, hmod⟩ | ⟨h1, h2, _⟩)
    · dsimp at h1; omega
    · have hv_cases : v.val = 0 ∨ v.val = 2 * k - 1 ∨ v.val = 4 * k - 2 := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hq_lt : q < 3 := by
          have : (2 * k - 1) * q < (2 * k - 1) * 3 := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
        rcases hq_cases with rfl | rfl | rfl <;> omega
      rcases hv_cases with h0 | h1 | h2
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext h2))
    · dsimp at h2; omega
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega, by simp⟩)
    · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega, Nat.mod_self _⟩)
    · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega, by
        dsimp only; rw [show 4 * k - 2 = (2 * k - 1) * 2 by omega, Nat.mul_mod_right]⟩)

lemma barrierGraph_neighborFinset_outer_hub {k : ℕ} (hk : 1 ≤ k) {u : Fin (6 * k - 2)}
    (hu : u.val < 6 * k - 3) (hmod : u.val % (2 * k - 1) = 0) :
    (barrierGraph k hk).neighborFinset u =
      {⟨(u.val + 1) % (6 * k - 3), by have := Nat.mod_lt (u.val + 1) (by omega : 0 < 6 * k - 3); omega⟩,
       ⟨(u.val + (6 * k - 3) - 1) % (6 * k - 3), by have := Nat.mod_lt (u.val + (6 * k - 3) - 1) (by omega : 0 < 6 * k - 3); omega⟩,
       ⟨6 * k - 3, by omega⟩} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  change barrierAdj k u v ↔ _
  unfold barrierAdj
  constructor
  · rintro (⟨_, hv, h1 | h2⟩ | ⟨h1, _, _⟩ | ⟨hv, _, _⟩)
    · exact Or.inl (Fin.ext h1.symm)
    · exact Or.inr (Or.inl (Fin.ext ((barrier_mod_prev (by omega) hu hv).mp h2)))
    · omega
    · exact Or.inr (Or.inr (Fin.ext hv))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨hu, Nat.mod_lt _ (by omega), Or.inl rfl⟩
    · exact Or.inl ⟨hu, Nat.mod_lt _ (by omega), Or.inr ((barrier_mod_prev (by omega) hu (Nat.mod_lt _ (by omega))).mpr rfl)⟩
    · exact Or.inr (Or.inr ⟨rfl, hu, hmod⟩)

lemma barrierGraph_neighborFinset_outer_deg2 {k : ℕ} (hk : 1 ≤ k) {u : Fin (6 * k - 2)}
    (hu : u.val < 6 * k - 3) (hmod : u.val % (2 * k - 1) ≠ 0) :
    (barrierGraph k hk).neighborFinset u =
      {⟨(u.val + 1) % (6 * k - 3), by have := Nat.mod_lt (u.val + 1) (by omega : 0 < 6 * k - 3); omega⟩,
       ⟨(u.val + (6 * k - 3) - 1) % (6 * k - 3), by have := Nat.mod_lt (u.val + (6 * k - 3) - 1) (by omega : 0 < 6 * k - 3); omega⟩} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  change barrierAdj k u v ↔ _
  unfold barrierAdj
  constructor
  · rintro (⟨_, hv, h1 | h2⟩ | ⟨h1, _, _⟩ | ⟨_, _, hm⟩)
    · exact Or.inl (Fin.ext h1.symm)
    · exact Or.inr (Fin.ext ((barrier_mod_prev (by omega) hu hv).mp h2))
    · omega
    · exact absurd hm hmod
  · rintro (rfl | rfl)
    · exact Or.inl ⟨hu, Nat.mod_lt _ (by omega), Or.inl rfl⟩
    · exact Or.inl ⟨hu, Nat.mod_lt _ (by omega), Or.inr ((barrier_mod_prev (by omega) hu (Nat.mod_lt _ (by omega))).mpr rfl)⟩

/-- Every vertex of `barrierGraph k hk` has degree `≤ 3`. -/
lemma barrierGraph_degree_le_three {k : ℕ} (hk : 1 ≤ k) (u : Fin (6 * k - 2)) :
    (barrierGraph k hk).degree u ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hu : u.val < 6 * k - 3
  · by_cases hm : u.val % (2 * k - 1) = 0
    · rw [barrierGraph_neighborFinset_outer_hub hk hu hm]
      exact (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le (⟨(u.val + (6 * k - 3) - 1) % (6 * k - 3), by have := Nat.mod_lt (u.val + (6 * k - 3) - 1) (by omega : 0 < 6 * k - 3); omega⟩ : Fin (6 * k - 2)) {⟨6 * k - 3, by omega⟩}; simp at this ⊢; omega)
    · rw [barrierGraph_neighborFinset_outer_deg2 hk hu hm]
      exact (Finset.card_insert_le _ _).trans (by simp)
  · have hu_eq : u = ⟨6 * k - 3, by omega⟩ := Fin.ext (by dsimp; have := u.isLt; omega)
    rw [hu_eq, barrierGraph_neighborFinset_hub hk]
    exact (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le (⟨2 * k - 1, by omega⟩ : Fin (6 * k - 2)) {⟨4 * k - 2, by omega⟩}; simp at this ⊢; omega)

/-! ### Exact Integer Fractional Orientation: `mad(barrierGraph k hk) = 6k / (3k - 1)` -/

/-- Exact integer edge-to-endpoint weight function (total `6k - 2` per edge, `6k` per vertex). -/
def barrierWeight (k : ℕ) (u v : Fin (6 * k - 2)) : ℕ :=
  let M := 6 * k - 3
  let step := 2 * k - 1
  if u.val = M then 2 * k
  else if v.val = M then 4 * k - 2
  else if (u.val + 1) % M = v.val then k + 1 + 2 * (u.val % step)
  else 5 * k - 3 - 2 * (v.val % step)

/-- On every edge `(u, v)` of `barrierGraph k hk`, `barrierWeight k u v + barrierWeight k v u = 6 * k - 2`. -/
lemma barrierWeight_pair_sum {k : ℕ} (hk : 1 ≤ k) {u v : Fin (6 * k - 2)}
    (huv : (barrierGraph k hk).Adj u v) :
    barrierWeight k u v + barrierWeight k v u = 6 * k - 2 := by
  change barrierAdj k u v at huv
  unfold barrierAdj at huv
  unfold barrierWeight
  rcases huv with ⟨hu, hv, hfwd | hbwd⟩ | ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
  · have hune : u.val ≠ 6 * k - 3 := by omega
    have hvne : v.val ≠ 6 * k - 3 := by omega
    have hnot_bwd : (v.val + 1) % (6 * k - 3) ≠ u.val := by
      intro h
      have h1 := (barrier_mod_prev (by omega) hu hv).mp h
      exact barrier_succ_ne_prev (by omega) hu (hfwd.trans h1)
    simp only [hune, hvne, hfwd, hnot_bwd, ↓reduceIte]
    have hmod_lt : u.val % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt _ (by omega)
    omega
  · have hune : u.val ≠ 6 * k - 3 := by omega
    have hvne : v.val ≠ 6 * k - 3 := by omega
    have hnot_fwd : (u.val + 1) % (6 * k - 3) ≠ v.val := by
      intro h
      have h1 := (barrier_mod_prev (by omega) hv hu).mp h
      exact barrier_succ_ne_prev (by omega) hv (hbwd.trans h1)
    simp only [hune, hvne, hbwd, hnot_fwd, ↓reduceIte]
    have hmod_lt : v.val % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt _ (by omega)
    omega
  · have hvne : v.val ≠ 6 * k - 3 := by omega
    simp only [hu, hvne, ↓reduceIte]; omega
  · have hune : u.val ≠ 6 * k - 3 := by omega
    simp only [hv, hune, ↓reduceIte]; omega

/-- For EVERY vertex `u` of `barrierGraph k hk`, `∑ v ∈ N(u), barrierWeight k u v = 6 * k`! -/
lemma barrierWeight_vertex_sum {k : ℕ} (hk : 1 ≤ k) (u : Fin (6 * k - 2)) :
    ∑ v ∈ (barrierGraph k hk).neighborFinset u, barrierWeight k u v = 6 * k := by
  by_cases hu : u.val < 6 * k - 3
  · let vf : Fin (6 * k - 2) := ⟨(u.val + 1) % (6 * k - 3), by have := Nat.mod_lt (u.val + 1) (by omega : 0 < 6 * k - 3); omega⟩
    let vb : Fin (6 * k - 2) := ⟨(u.val + (6 * k - 3) - 1) % (6 * k - 3), by have := Nat.mod_lt (u.val + (6 * k - 3) - 1) (by omega : 0 < 6 * k - 3); omega⟩
    have hfb_ne : vf ≠ vb := fun h => barrier_succ_ne_prev (by omega) hu (congrArg Fin.val h)
    have hune : u.val ≠ 6 * k - 3 := by omega
    have hvf_lt : vf.val < 6 * k - 3 := Nat.mod_lt _ (by omega)
    have hvb_lt : vb.val < 6 * k - 3 := Nat.mod_lt _ (by omega)
    have hvf_ne : vf.val ≠ 6 * k - 3 := by omega
    have hvb_ne : vb.val ≠ 6 * k - 3 := by omega
    have hwf : barrierWeight k u vf = k + 1 + 2 * (u.val % (2 * k - 1)) := by
      unfold barrierWeight
      dsimp only
      have h1 : (u.val + 1) % (6 * k - 3) = vf.val := rfl
      simp only [hune, hvf_ne, h1, ↓reduceIte]
    have hwb : barrierWeight k u vb = 5 * k - 3 - 2 * (vb.val % (2 * k - 1)) := by
      unfold barrierWeight
      dsimp only
      have h1 : (u.val + 1) % (6 * k - 3) ≠ vb.val := barrier_succ_ne_prev (by omega) hu
      simp only [hune, hvb_ne, h1, ↓reduceIte]
    have hvb_mod : (u.val % (2 * k - 1) = 0 → vb.val % (2 * k - 1) = (2 * k - 1) - 1) ∧
        (u.val % (2 * k - 1) ≠ 0 → vb.val % (2 * k - 1) = u.val % (2 * k - 1) - 1) := by
      have hM_mul : 6 * k - 3 = 3 * (2 * k - 1) := by omega
      have hvb_val : vb.val = (u.val + (6 * k - 3) - 1) % (6 * k - 3) := rfl
      have hmod_step : vb.val % (2 * k - 1) = (u.val + (6 * k - 3) - 1) % (2 * k - 1) := by
        rw [hvb_val, hM_mul, Nat.mod_mul_left_mod]
      constructor
      · intro h0
        rw [hmod_step]
        by_cases hs1 : 2 * k - 1 = 1
        · simp [hs1, Nat.mod_one]
        · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
          have heq : u.val + (6 * k - 3) - 1 = (2 * k - 1) * (q + 2) + ((2 * k - 1) - 1) := by
            have : (2 * k - 1) * (q + 2) = (2 * k - 1) * q + 2 * (2 * k - 1) := by ring
            omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : (2 * k - 1) - 1 < 2 * k - 1)]
      · intro hne
        rw [hmod_step]
        have hlt := Nat.mod_lt u.val (by omega : 0 < 2 * k - 1)
        have hdiv : u.val = (2 * k - 1) * (u.val / (2 * k - 1)) + u.val % (2 * k - 1) :=
          (Nat.div_add_mod u.val (2 * k - 1)).symm
        have heq : u.val + (6 * k - 3) - 1 = (2 * k - 1) * (u.val / (2 * k - 1) + 3) + (u.val % (2 * k - 1) - 1) := by
          have : (2 * k - 1) * (u.val / (2 * k - 1) + 3) = (2 * k - 1) * (u.val / (2 * k - 1)) + 3 * (2 * k - 1) := by ring
          omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : u.val % (2 * k - 1) - 1 < 2 * k - 1)]
    by_cases hm : u.val % (2 * k - 1) = 0
    · rw [barrierGraph_neighborFinset_outer_hub hk hu hm]
      let vh : Fin (6 * k - 2) := ⟨6 * k - 3, by omega⟩
      have hfh_ne : vf ≠ vh := fun h => hvf_ne (congrArg Fin.val h)
      have hbh_ne : vb ≠ vh := fun h => hvb_ne (congrArg Fin.val h)
      have hwh : barrierWeight k u vh = 4 * k - 2 := by
        unfold barrierWeight; dsimp only [vh]; simp only [hune, ↓reduceIte]
      change ∑ v ∈ ({vf, vb, vh} : Finset (Fin (6 * k - 2))), barrierWeight k u v = 6 * k
      rw [Finset.sum_insert (by simp [hfb_ne, hfh_ne]), Finset.sum_pair hbh_ne, hwf, hwb, hwh, hm, hvb_mod.1 hm]
      omega
    · rw [barrierGraph_neighborFinset_outer_deg2 hk hu hm]
      change ∑ v ∈ ({vf, vb} : Finset (Fin (6 * k - 2))), barrierWeight k u v = 6 * k
      rw [Finset.sum_pair hfb_ne, hwf, hwb, hvb_mod.2 hm]
      have hlt := Nat.mod_lt u.val (by omega : 0 < 2 * k - 1)
      omega
  · have hu_eq : u = ⟨6 * k - 3, by omega⟩ := Fin.ext (by dsimp; have := u.isLt; omega)
    rw [hu_eq, barrierGraph_neighborFinset_hub hk]
    have h01 : (⟨0, by omega⟩ : Fin (6 * k - 2)) ≠ ⟨2 * k - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h02 : (⟨0, by omega⟩ : Fin (6 * k - 2)) ≠ ⟨4 * k - 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h12 : (⟨2 * k - 1, by omega⟩ : Fin (6 * k - 2)) ≠ ⟨4 * k - 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    unfold barrierWeight; simp; omega

/-- Helper: double-counting edge weights on an induced subgraph `G.induce S`. -/
lemma barrier_induce_weight_bound {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin (6 * k - 2))) :
    (3 * k - 1) * ((barrierGraph k hk).induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card ≤
      3 * k * S.card := by
  let G := barrierGraph k hk
  -- Sum over all directed edges (u, v) in S × S with G.Adj u v!
  have hdouble :
      ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), barrierWeight k u v =
        (6 * k - 2) * (G.induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card := by
    -- Pair each directed edge (u, v) with (v, u) on each undirected edge e ∈ (G.induce S).edgeFinset!
    let dirE := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
    have hsum1 : ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), barrierWeight k u v =
        ∑ p ∈ dirE, barrierWeight k p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_filter]
    rw [hsum1]
    -- Reversing (u, v) ↦ (v, u) is an involution on dirE!
    have hswap : ∑ p ∈ dirE, barrierWeight k p.1 p.2 = ∑ p ∈ dirE, barrierWeight k p.2 p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hadj.symm⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp
        obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hadj.symm⟩, rfl⟩
      · intro _ _; rfl
    have h2sum : 2 * ∑ p ∈ dirE, barrierWeight k p.1 p.2 = (6 * k - 2) * dirE.card := by
      have hadd : 2 * ∑ p ∈ dirE, barrierWeight k p.1 p.2 =
          ∑ p ∈ dirE, (barrierWeight k p.1 p.2 + barrierWeight k p.2 p.1) := by
        rw [Finset.sum_add_distrib, ← hswap, two_mul]
      rw [hadd]
      have hconst : ∑ p ∈ dirE, (barrierWeight k p.1 p.2 + barrierWeight k p.2 p.1) =
          ∑ _p ∈ dirE, (6 * k - 2) :=
        Finset.sum_congr rfl fun p hp => barrierWeight_pair_sum hk (Finset.mem_filter.mp hp).2
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    -- And dirE.card = 2 * (G.induce S).edgeFinset.card by handshaking on G.induce S!
    have hdir_card : dirE.card = 2 * (G.induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card := by
      have hhs := (G.induce (S : Set (Fin (6 * k - 2)))).sum_degrees_eq_twice_card_edges
      rw [← hhs]
      have h1 : dirE.card = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
        simp only [dirE, Finset.card_filter, Finset.sum_product]
      rw [h1]
      refine Finset.sum_bij (fun (u : Fin (6 * k - 2)) (hu : u ∈ S) => (⟨u, hu⟩ : S)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro u _; exact ⟨u.val, u.property, Subtype.eta u u.property⟩
      · intro u hu
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hv).2
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨w.val, Finset.mem_filter.mpr ⟨w.property, hw⟩, Subtype.eta w w.property⟩
    rw [hdir_card] at h2sum
    have : 2 * ∑ p ∈ dirE, barrierWeight k p.1 p.2 =
        2 * ((6 * k - 2) * (G.induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) this
  have hle : ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), barrierWeight k u v ≤ 6 * k * S.card := by
    calc ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), barrierWeight k u v
        ≤ ∑ u ∈ S, ∑ v ∈ G.neighborFinset u, barrierWeight k u v := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset fun v hv => ?_
          exact (G.mem_neighborFinset u v).mpr (Finset.mem_filter.mp hv).2
      _ = ∑ _u ∈ S, (6 * k) := Finset.sum_congr rfl fun u _ => barrierWeight_vertex_sum hk u
      _ = 6 * k * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hdouble] at hle
  have h2 : 2 * ((3 * k - 1) * (G.induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card) ≤
      2 * (3 * k * S.card) := by
    have h6 : 2 * (3 * k - 1) = 6 * k - 2 := by omega
    calc 2 * ((3 * k - 1) * (G.induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card)
        = (2 * (3 * k - 1)) * (G.induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card := by ring
      _ = (6 * k - 2) * (G.induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card := by rw [h6]
      _ ≤ 6 * k * S.card := hle
      _ = 2 * (3 * k * S.card) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by omega : 0 < 2)

/-- Exact global edge count: `barrierGraph k hk` has `6 * k` edges, so `(3k - 1) * |E| = 3k * |V|`. -/
lemma barrierGraph_card_edges {k : ℕ} (hk : 1 ≤ k) :
    (barrierGraph k hk).edgeFinset.card = 6 * k := by
  let G := barrierGraph k hk
  have h1 : ∑ u : Fin (6 * k - 2), ∑ v ∈ G.neighborFinset u, barrierWeight k u v =
      (6 * k) * (6 * k - 2) := by
    have : ∑ u : Fin (6 * k - 2), ∑ v ∈ G.neighborFinset u, barrierWeight k u v =
        ∑ _u : Fin (6 * k - 2), (6 * k) :=
      Finset.sum_congr rfl fun u _ => barrierWeight_vertex_sum hk u
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  -- Also equals (6k - 2) * G.edgeFinset.card by pairing directed edges!
  have h2 : ∑ u : Fin (6 * k - 2), ∑ v ∈ G.neighborFinset u, barrierWeight k u v =
      (6 * k - 2) * G.edgeFinset.card := by
    let dirE := (Finset.univ ×ˢ Finset.univ : Finset (Fin (6 * k - 2) × Fin (6 * k - 2))).filter
      (fun p => G.Adj p.1 p.2)
    have hsum1 : ∑ u : Fin (6 * k - 2), ∑ v ∈ G.neighborFinset u, barrierWeight k u v =
        ∑ p ∈ dirE, barrierWeight k p.1 p.2 := by
      dsimp only [dirE]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [hsum1]
    have hswap : ∑ p ∈ dirE, barrierWeight k p.1 p.2 = ∑ p ∈ dirE, barrierWeight k p.2 p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          (Finset.mem_filter.mp hp).2.symm⟩
      · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          (Finset.mem_filter.mp hp).2.symm⟩, rfl⟩
      · intro _ _; rfl
    have h2s : 2 * ∑ p ∈ dirE, barrierWeight k p.1 p.2 = (6 * k - 2) * dirE.card := by
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      have hc : ∑ p ∈ dirE, (barrierWeight k p.1 p.2 + barrierWeight k p.2 p.1) =
          ∑ _p ∈ dirE, (6 * k - 2) :=
        Finset.sum_congr rfl fun p hp => barrierWeight_pair_sum hk (Finset.mem_filter.mp hp).2
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdc : dirE.card = 2 * G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simp only [dirE, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [hdc] at h2s
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by linarith)
  rw [h2] at h1
  have hpos : 0 < 6 * k - 2 := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)

/-! ### Girth `≥ 2 * k + 1` of `barrierGraph k hk` -/

/-- Any walk in `barrierGraph k hk` avoiding the hub `⟨6 * k - 3, _⟩` lifts to a walk in
`cycleGraph (6 * k - 3)` of the same length, preserving endpoints! -/
lemma barrierGraph_walk_avoid_hub {k : ℕ} (hk : 1 ≤ k) {u v : Fin (6 * k - 2)}
    (p : (barrierGraph k hk).Walk u v) (hno : ⟨6 * k - 3, by omega⟩ ∉ p.support) :
    ∃ (hu : u.val < 6 * k - 3) (hv : v.val < 6 * k - 3)
      (q : (cycleGraph (6 * k - 3)).Walk ⟨u.val, hu⟩ ⟨v.val, hv⟩),
      q.length = p.length ∧
      (∀ i ≤ p.length, (q.getVert i).val = (p.getVert i).val) := by
  induction p with
  | @nil u =>
    have hu : u.val < 6 * k - 3 := by
      have hne : u ≠ ⟨6 * k - 3, by omega⟩ := fun h => hno (h ▸ Walk.start_mem_support Walk.nil)
      have hval_ne : u.val ≠ 6 * k - 3 := fun h => hne (Fin.ext h)
      have := u.isLt; omega
    refine ⟨hu, hu, Walk.nil, rfl, fun i hi => by simp at hi; subst hi; rfl⟩
  | @cons a b c hab r ih =>
    have ha_ne : a ≠ ⟨6 * k - 3, by omega⟩ := fun h => hno (h ▸ Walk.start_mem_support (Walk.cons hab r))
    have ha_val_ne : a.val ≠ 6 * k - 3 := fun h => ha_ne (Fin.ext h)
    have ha_lt : a.val < 6 * k - 3 := by have := a.isLt; omega
    have hr_no : ⟨6 * k - 3, by omega⟩ ∉ r.support := fun h => hno (by simp [h])
    obtain ⟨hb_lt, hc_lt, q, hqlen, hqget⟩ := ih hr_no
    have hab_c : (cycleGraph (6 * k - 3)).Adj ⟨a.val, ha_lt⟩ ⟨b.val, hb_lt⟩ := by
      change barrierAdj k a b at hab
      unfold barrierAdj at hab
      rcases hab with ⟨_, _, h1 | h2⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
      · rw [SimpleGraph.cycleGraph_adj']
        right; rw [Fin.val_sub]; dsimp only
        have hM : 3 ≤ 6 * k - 3 := by omega
        by_cases hlt : a.val + 1 < 6 * k - 3
        · rw [Nat.mod_eq_of_lt hlt] at h1
          rw [show (6 * k - 3) - a.val + b.val = (6 * k - 3) + 1 by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 6 * k - 3)]
        · rw [show a.val + 1 = 6 * k - 3 by omega, Nat.mod_self] at h1
          rw [show (6 * k - 3) - a.val + b.val = 1 by omega,
            Nat.mod_eq_of_lt (by omega : 1 < 6 * k - 3)]
      · rw [SimpleGraph.cycleGraph_adj']
        left; rw [Fin.val_sub]; dsimp only
        have hM : 3 ≤ 6 * k - 3 := by omega
        by_cases hlt : b.val + 1 < 6 * k - 3
        · rw [Nat.mod_eq_of_lt hlt] at h2
          rw [show (6 * k - 3) - b.val + a.val = (6 * k - 3) + 1 by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 6 * k - 3)]
        · rw [show b.val + 1 = 6 * k - 3 by omega, Nat.mod_self] at h2
          rw [show (6 * k - 3) - b.val + a.val = 1 by omega,
            Nat.mod_eq_of_lt (by omega : 1 < 6 * k - 3)]
      · omega
      · omega
    refine ⟨ha_lt, hc_lt, Walk.cons hab_c q, by simp [hqlen], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => exact hqget i (by simp at hi; omega)

/-- Every cycle in `barrierGraph k hk` has length at least `2 * k + 1` (so `egirth ≥ 2 * k + 1`). -/
lemma barrierGraph_cycle_length_ge {k : ℕ} (hk : 1 ≤ k) {v : Fin (6 * k - 2)}
    (p : (barrierGraph k hk).Walk v v) (hp : p.IsCycle) :
    2 * k + 1 ≤ p.length := by
  let hub : Fin (6 * k - 2) := ⟨6 * k - 3, by omega⟩
  by_cases hhub : hub ∈ p.support
  · -- Rotate p so it starts and ends at `hub`!
    let q := p.rotate hub hhub
    have hq_cyc : q.IsCycle := hp.rotate hhub
    have hq_len : q.length = p.length := Walk.length_rotate p hub hhub
    have hq3 : 3 ≤ q.length := hq_cyc.three_le_length
    -- Extract the subwalk r from q.getVert 1 to q.getVert (q.length - 1) of length q.length - 2 avoiding hub!
    cases hq_eq : q with
    | nil => exact absurd hq_eq hq_cyc.ne_nil
    | @cons _ u _ h_hu r0 =>
      -- Drop the last edge of r0 (which ends at hub)!
      have hr0_len : r0.length = q.length - 1 := by
        have := congrArg Walk.length hq_eq; simp at this; omega
      have hr0_pos : 2 ≤ r0.length := by omega
      -- r0.reverse starts at hub, so r0.reverse = Walk.cons h_hw r_rev!
      cases hrev : r0.reverse with
      | nil =>
        have : r0.reverse.length = 0 := by rw [hrev]; rfl
        rw [Walk.length_reverse] at this; omega
      | @cons _ w _ h_hw r_rev =>
        let r := r_rev.reverse
        have hr_len : r.length = p.length - 2 := by
          have h1 : r0.reverse.length = r_rev.length + 1 := by rw [hrev]; rfl
          rw [Walk.length_reverse] at h1
          have h2 : r.length = r_rev.length := Walk.length_reverse r_rev
          omega
        -- hub ∉ r.support because q.support.tail = r0.support = r.support ++ [hub] is Nodup!
        have hr_no_hub : hub ∉ r.support := by
          have hnd := hq_cyc.support_nodup
          rw [hq_eq, Walk.support_cons, List.tail_cons] at hnd
          have hr0_sup : r0.support = r.support ++ [hub] := by
            have := congrArg Walk.support hrev
            rw [Walk.support_reverse, Walk.support_cons] at this
            have := congrArg List.reverse this
            simpa [r, Walk.support_reverse] using this
          rw [hr0_sup, List.nodup_append] at hnd
          intro hmem
          exact hnd.2.2 hub hmem hub (List.mem_singleton_self hub) rfl
        -- Both u and w are adjacent to hub, and u ≠ w!
        have huw_ne : u ≠ w := by
          have hnd := hq_cyc.support_nodup
          rw [hq_eq, Walk.support_cons, List.tail_cons] at hnd
          have hr0_sup : r0.support = r.support ++ [hub] := by
            have := congrArg Walk.support hrev
            rw [Walk.support_reverse, Walk.support_cons] at this
            have := congrArg List.reverse this
            simpa [r, Walk.support_reverse] using this
          -- Actually u = r.getVert 0 and w = r.getVert r.length, and r.length ≥ 1 (since r.length = p.length - 2 ≥ 1)!
          have hr_nd : r.support.Nodup := by
            rw [hr0_sup, List.nodup_append] at hnd; exact hnd.1
          have hr_pos : 1 ≤ r.length := by omega
          intro heq
          have h0 : r.support[0]'(by rw [Walk.length_support]; omega) = u := by simp
          have hl : r.support[r.length]'(by rw [Walk.length_support]; omega) = w := by
            rw [Walk.support_getElem_eq_getVert, Walk.getVert_length]
          have hidx : (⟨0, by rw [Walk.length_support]; omega⟩ : Fin r.support.length) =
              ⟨r.length, by rw [Walk.length_support]; omega⟩ :=
            (List.nodup_iff_injective_getElem.mp hr_nd) (h0.trans (heq.trans hl.symm))
          have := congrArg Fin.val hidx; dsimp at this; omega
        have hu_mem : u ∈ (barrierGraph k hk).neighborFinset hub := (SimpleGraph.mem_neighborFinset _ _ _).mpr h_hu
        have hw_mem : w ∈ (barrierGraph k hk).neighborFinset hub := (SimpleGraph.mem_neighborFinset _ _ _).mpr h_hw
        rw [barrierGraph_neighborFinset_hub hk] at hu_mem hw_mem
        obtain ⟨hu_lt, hw_lt, qc, hqclen, _⟩ := barrierGraph_walk_avoid_hub hk r hr_no_hub
        obtain ⟨s, hs_le, _, ⟨t, ht⟩⟩ := cycleGraph_walk_displacement (by omega : 3 ≤ 6 * k - 3) qc
        dsimp only at ht
        -- u.val and w.val are distinct elements of {0, 2k - 1, 4k - 2}!
        have hu_mod : u.val % (2 * k - 1) = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with rfl | rfl | rfl
          · simp
          · exact Nat.mod_self _
          · dsimp only; rw [show 4 * k - 2 = (2 * k - 1) * 2 by omega, Nat.mul_mod_right]
        have hw_mod : w.val % (2 * k - 1) = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl | rfl
          · simp
          · exact Nat.mod_self _
          · dsimp only; rw [show 4 * k - 2 = (2 * k - 1) * 2 by omega, Nat.mul_mod_right]
        -- Since (u.val + s - w.val) is divisible by 6k - 3 = 3*(2k - 1), s is divisible by 2k - 1!
        have hs_dvd : ((2 * k - 1 : ℕ) : ℤ) ∣ s := by
          obtain ⟨qu, hqu⟩ := Nat.dvd_of_mod_eq_zero hu_mod
          obtain ⟨qw, hqw⟩ := Nat.dvd_of_mod_eq_zero hw_mod
          refine ⟨3 * t + (qw : ℤ) - (qu : ℤ), ?_⟩
          have hM : ((6 * k - 3 : ℕ) : ℤ) = 3 * ((2 * k - 1 : ℕ) : ℤ) := by omega
          have huZ : (u.val : ℤ) = ((2 * k - 1 : ℕ) : ℤ) * (qu : ℤ) := by exact_mod_cast hqu
          have hwZ : (w.val : ℤ) = ((2 * k - 1 : ℕ) : ℤ) * (qw : ℤ) := by exact_mod_cast hqw
          rw [hM] at ht; linarith
        -- And s ≠ 0 because u ≠ w and u.val, w.val < 6k - 3!
        have hs_ne0 : s ≠ 0 := by
          intro h0; rw [h0, add_zero] at ht
          have ht0 : t = 0 := by nlinarith
          rw [ht0, mul_zero] at ht
          have : u.val = w.val := by omega
          exact huw_ne (Fin.ext this)
        obtain ⟨d, hd⟩ := hs_dvd
        have hd_ne : d ≠ 0 := by intro h; rw [h, mul_zero] at hd; exact hs_ne0 hd
        have hstep_le : ((2 * k - 1 : ℕ) : ℤ) ≤ |s| := by
          rw [hd, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ ((2 * k - 1 : ℕ) : ℤ))]
          have hd1 : 1 ≤ |d| := by
            rcases lt_or_gt_of_ne hd_ne with h | h
            · rw [abs_of_neg h]; omega
            · rw [abs_of_pos h]; omega
          nlinarith
        omega
  · -- hub ∉ p.support: p lifts to a cycle in cycleGraph (6 * k - 3)!
    obtain ⟨hv_lt, _, q, hqlen, hqget⟩ := barrierGraph_walk_avoid_hub hk p hhub
    -- q is a closed walk of length ≥ 3 in cycleGraph (6 * k - 3) with no repeated vertices in tail!
    have hp3 : 3 ≤ p.length := hp.three_le_length
    -- In cycleGraph M (M ≥ 3), every vertex has degree 2, so a simple cycle has length M!
    -- Even simpler: every step changes val by +1 or -1 (mod M), and consecutive steps have the SAME sign!
    let M := 6 * k - 3
    have hM3 : 3 ≤ M := by omega
    let stepSign : ℕ → ℤ := fun i =>
      if ((q.getVert i).val + 1) % M = (q.getVert (i + 1)).val then 1 else -1
    have hstep_adj : ∀ i < q.length,
        ((q.getVert i).val + 1) % M = (q.getVert (i + 1)).val ∨
        ((q.getVert (i + 1)).val + 1) % M = (q.getVert i).val := by
      intro i hi
      have hadj := q.adj_getVert_succ hi
      rw [SimpleGraph.cycleGraph_adj'] at hadj
      rcases hadj with h1 | h2
      · right
        rw [Fin.val_sub] at h1
        have ha := (q.getVert i).isLt; have hb := (q.getVert (i + 1)).isLt
        by_cases hle : (q.getVert (i + 1)).val ≤ (q.getVert i).val
        · rw [show M - (q.getVert (i + 1)).val + (q.getVert i).val =
            M + ((q.getVert i).val - (q.getVert (i + 1)).val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          rw [show (q.getVert (i + 1)).val + 1 = M by omega, Nat.mod_self]; omega
      · left
        rw [Fin.val_sub] at h2
        have ha := (q.getVert i).isLt; have hb := (q.getVert (i + 1)).isLt
        by_cases hle : (q.getVert i).val ≤ (q.getVert (i + 1)).val
        · rw [show M - (q.getVert i).val + (q.getVert (i + 1)).val =
            M + ((q.getVert (i + 1)).val - (q.getVert i).val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          rw [show (q.getVert i).val + 1 = M by omega, Nat.mod_self]; omega
    -- No backtracking: q.getVert i ≠ q.getVert (i + 2) for all i + 2 ≤ q.length!
    have hno_back : ∀ i, i + 2 ≤ q.length → q.getVert i ≠ q.getVert (i + 2) := by
      intro i hi heq
      have hval : (p.getVert i).val = (p.getVert (i + 2)).val := by
        rw [← hqget i (by omega), ← hqget (i + 2) (by omega), heq]
      have hp_eq : p.getVert i = p.getVert (i + 2) := Fin.ext hval
      have hnd := hp.support_nodup
      have htl : p.support.tail.length = p.length := by rw [List.length_tail, Walk.length_support]; omega
      have hgt : ∀ (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ p.length),
          p.support.tail[j - 1]'(by omega) = p.getVert j := fun j h1 h2 => by
        rw [List.getElem_tail, Walk.support_getElem_eq_getVert p (by rw [Walk.length_support]; omega)]
        congr 1; omega
      by_cases hi0 : i = 0
      · subst hi0
        have h0p : p.getVert 0 = p.getVert p.length := by rw [Walk.getVert_zero, Walk.getVert_length]
        rw [h0p] at hp_eq
        have hidx : (⟨p.length - 1, by omega⟩ : Fin p.support.tail.length) = ⟨1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd)
            ((hgt p.length (by omega) le_rfl).trans (hp_eq.trans (hgt 2 (by omega) (by omega)).symm))
        have := congrArg Fin.val hidx; dsimp at this; omega
      · have hidx : (⟨i - 1, by omega⟩ : Fin p.support.tail.length) = ⟨i + 1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd)
            ((hgt i (by omega) (by omega)).trans (hp_eq.trans (hgt (i + 2) (by omega) (by omega)).symm))
        have := congrArg Fin.val hidx; dsimp at this; omega
    -- Consecutive steps have the same sign!
    have hsame : ∀ i, i + 1 < q.length → stepSign (i + 1) = stepSign i := by
      intro i hi
      unfold stepSign
      rcases hstep_adj i (by omega) with hf1 | hb1 <;> rcases hstep_adj (i + 1) hi with hf2 | hb2
      · simp only [hf1, hf2, ↓reduceIte]
      · exfalso
        have hprev := (barrier_mod_prev hM3 (q.getVert (i + 1)).isLt (q.getVert (i + 2)).isLt).mp hb2
        have hprev0 := (barrier_mod_prev hM3 (q.getVert (i + 1)).isLt (q.getVert i).isLt).mp hf1
        exact hno_back i (by omega) (Fin.ext (hprev0.trans hprev.symm))
      · exfalso
        have h1 : (q.getVert i).val = (q.getVert (i + 2)).val := hb1.symm.trans hf2
        exact hno_back i (by omega) (Fin.ext h1)
      · have hnf1 : ((q.getVert i).val + 1) % M ≠ (q.getVert (i + 1)).val := fun hf =>
          barrier_succ_ne_prev hM3 (q.getVert i).isLt
            (hf.trans ((barrier_mod_prev hM3 (q.getVert i).isLt (q.getVert (i + 1)).isLt).mp hb1))
        have hnf2 : ((q.getVert (i + 1)).val + 1) % M ≠ (q.getVert (i + 2)).val := fun hf =>
          barrier_succ_ne_prev hM3 (q.getVert (i + 1)).isLt
            (hf.trans ((barrier_mod_prev hM3 (q.getVert (i + 1)).isLt (q.getVert (i + 2)).isLt).mp hb2))
        simp only [hnf1, hnf2, ↓reduceIte]
    have hall_same : ∀ i < q.length, stepSign i = stepSign 0 := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => exact (hsame i hi).trans (ih (by omega))
    -- By induction on j ≤ q.length: (M : ℤ) ∣ ((q.getVert 0).val + j * stepSign 0 - (q.getVert j).val)!
    have hprog : ∀ j ≤ q.length,
        (M : ℤ) ∣ (((q.getVert 0).val : ℤ) + (j : ℤ) * stepSign 0 - (q.getVert j).val) := by
      intro j hj
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨t, ht⟩ := ih (by omega)
        have hsj := hall_same j (by omega)
        have hstep := hstep_adj j (by omega)
        have hdiff : (M : ℤ) ∣ (((q.getVert (j + 1)).val : ℤ) - (q.getVert j).val - stepSign j) := by
          unfold stepSign
          rcases hstep with hf | hb
          · simp only [hf, ↓reduceIte]
            have ha := (q.getVert j).isLt
            by_cases hlt : (q.getVert j).val + 1 < M
            · rw [Nat.mod_eq_of_lt hlt] at hf; exact ⟨0, by omega⟩
            · rw [show (q.getVert j).val + 1 = M by omega, Nat.mod_self] at hf
              exact ⟨-1, by omega⟩
          · have hnf : ((q.getVert j).val + 1) % M ≠ (q.getVert (j + 1)).val := fun hf =>
              barrier_succ_ne_prev hM3 (q.getVert j).isLt
                (hf.trans ((barrier_mod_prev hM3 (q.getVert j).isLt (q.getVert (j + 1)).isLt).mp hb))
            simp only [hnf, ↓reduceIte]
            have hb_lt := (q.getVert (j + 1)).isLt
            by_cases hlt : (q.getVert (j + 1)).val + 1 < M
            · rw [Nat.mod_eq_of_lt hlt] at hb; exact ⟨0, by omega⟩
            · rw [show (q.getVert (j + 1)).val + 1 = M by omega, Nat.mod_self] at hb
              exact ⟨1, by omega⟩
        rw [hsj] at hdiff
        obtain ⟨d, hd⟩ := hdiff
        refine ⟨t - d, ?_⟩
        push_cast; linarith
    obtain ⟨t, ht⟩ := hprog q.length le_rfl
    rw [Walk.getVert_zero, Walk.getVert_length] at ht
    have hM_le : M ≤ q.length := by
      have hsign : stepSign 0 = 1 ∨ stepSign 0 = -1 := by unfold stepSign; split_ifs <;> simp
      have hdiv : (M : ℤ) ∣ (q.length : ℤ) := by
        rcases hsign with h | h
        · rw [h, mul_one] at ht; exact ⟨t, by linarith⟩
        · rw [h, mul_neg_one] at ht; exact ⟨-t, by linarith⟩
      obtain ⟨r, hr⟩ := hdiv
      have hr_pos : 1 ≤ r := by nlinarith
      nlinarith
    omega

lemma barrierGraph_egirth_ge {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ (barrierGraph k hk).egirth := by
  rw [SimpleGraph.le_egirth]
  intro v p hp
  exact_mod_cast barrierGraph_cycle_length_ge hk p hp

/-! ### Non-Homomorphism: `IsEmpty (barrierGraph k hk →g cycleGraph (2 * k + 1))` -/

/-- For every `k ≥ 1`, `barrierGraph k hk` admits NO homomorphism to `cycleGraph (2 * k + 1)`. -/
theorem barrierGraph_no_hom {k : ℕ} (hk : 1 ≤ k) :
    IsEmpty (barrierGraph k hk →g cycleGraph (2 * k + 1)) := by
  refine ⟨fun f => ?_⟩
  let hub : Fin (6 * k - 2) := ⟨6 * k - 3, by omega⟩
  let v0 : Fin (6 * k - 2) := ⟨0, by omega⟩
  let v1 : Fin (6 * k - 2) := ⟨2 * k - 1, by omega⟩
  let v2 : Fin (6 * k - 2) := ⟨4 * k - 2, by omega⟩
  have h0 : (cycleGraph (2 * k + 1)).Adj (f hub) (f v0) :=
    f.map_rel (Or.inr (Or.inl ⟨rfl, by dsimp [v0]; omega, by simp [v0]⟩))
  have h1 : (cycleGraph (2 * k + 1)).Adj (f hub) (f v1) :=
    f.map_rel (Or.inr (Or.inl ⟨rfl, by dsimp [v1]; omega, Nat.mod_self _⟩))
  have h2 : (cycleGraph (2 * k + 1)).Adj (f hub) (f v2) :=
    f.map_rel (Or.inr (Or.inl ⟨rfl, by dsimp [v2]; omega, by
      dsimp only [v2]; rw [show 4 * k - 2 = (2 * k - 1) * 2 by omega, Nat.mul_mod_right]⟩))
  -- Every vertex in cycleGraph (2 * k + 1) has at most 2 neighbours!
  have htwo_nb : ∀ a x : Fin (2 * k + 1), (cycleGraph (2 * k + 1)).Adj a x →
      x.val = (a.val + 1) % (2 * k + 1) ∨ x.val = (a.val + (2 * k + 1) - 1) % (2 * k + 1) := by
    intro a x hax
    rw [SimpleGraph.cycleGraph_adj'] at hax
    have ha := a.isLt; have hx := x.isLt
    rcases hax with h | h
    · right
      rw [Fin.val_sub] at h
      by_cases hle : x.val ≤ a.val
      · rw [show 2 * k + 1 - x.val + a.val = (2 * k + 1) + (a.val - x.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
        rw [show a.val + (2 * k + 1) - 1 = (a.val - 1) + (2 * k + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        have ha0 : a.val = 0 := by omega
        rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · left
      rw [Fin.val_sub] at h
      by_cases hle : a.val ≤ x.val
      · rw [show 2 * k + 1 - a.val + x.val = (2 * k + 1) + (x.val - a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        rw [show a.val + 1 = 2 * k + 1 by omega, Nat.mod_self]; omega
  -- By Pigeonhole among f v0, f v1, f v2, at least two are equal!
  have hdup : f v0 = f v1 ∨ f v1 = f v2 ∨ f v2 = f v0 := by
    rcases htwo_nb (f hub) (f v0) h0 with h0a | h0b <;>
      rcases htwo_nb (f hub) (f v1) h1 with h1a | h1b <;>
        rcases htwo_nb (f hub) (f v2) h2 with h2a | h2b
    · exact Or.inl (Fin.ext (h0a.trans h1a.symm))
    · exact Or.inl (Fin.ext (h0a.trans h1a.symm))
    · exact Or.inr (Or.inr (Fin.ext (h2a.trans h0a.symm)))
    · exact Or.inr (Or.inl (Fin.ext (h1b.trans h2b.symm)))
    · exact Or.inr (Or.inl (Fin.ext (h1a.trans h2a.symm)))
    · exact Or.inr (Or.inr (Fin.ext (h2b.trans h0b.symm)))
    · exact Or.inl (Fin.ext (h0b.trans h1b.symm))
    · exact Or.inl (Fin.ext (h0b.trans h1b.symm))
  -- Build a walk of length (2 * k - 1) in barrierGraph k hk from `a` to `(a + 2k - 1) % (6k - 3)`!
  have hpath : ∀ (start : ℕ) (hs : start < 6 * k - 3) (d : ℕ),
      ∃ p : (barrierGraph k hk).Walk ⟨start, by omega⟩
        ⟨(start + d) % (6 * k - 3), by have := Nat.mod_lt (start + d) (by omega : 0 < 6 * k - 3); omega⟩,
        p.length = d := by
    intro start hs d
    induction d with
    | zero =>
      refine ⟨(Walk.nil : (barrierGraph k hk).Walk ⟨start, by omega⟩ ⟨start, by omega⟩).copy rfl
        (Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt hs])), by simp⟩
    | succ d ih =>
      obtain ⟨p, hplen⟩ := ih
      let cur : Fin (6 * k - 2) :=
        ⟨(start + d) % (6 * k - 3), by have := Nat.mod_lt (start + d) (by omega : 0 < 6 * k - 3); omega⟩
      let nxt : Fin (6 * k - 2) :=
        ⟨(start + (d + 1)) % (6 * k - 3), by have := Nat.mod_lt (start + (d + 1)) (by omega : 0 < 6 * k - 3); omega⟩
      have hadj : (barrierGraph k hk).Adj cur nxt := by
        refine Or.inl ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Or.inl ?_⟩
        dsimp only [cur, nxt]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      exact ⟨p.concat hadj, by simp [hplen]⟩
  have hcontra : ∀ (a b : Fin (6 * k - 2)), a.val < 6 * k - 3 →
      b.val = (a.val + (2 * k - 1)) % (6 * k - 3) → f a = f b → False := by
    intro a b ha hb hfab
    obtain ⟨p, hplen⟩ := hpath a.val ha (2 * k - 1)
    have hbeq : (⟨(a.val + (2 * k - 1)) % (6 * k - 3),
        by have := Nat.mod_lt (a.val + (2 * k - 1)) (by omega : 0 < 6 * k - 3); omega⟩ : Fin (6 * k - 2)) = b :=
      Fin.ext hb.symm
    let p' : (barrierGraph k hk).Walk a b := p.copy (Fin.ext rfl) hbeq
    let q : (cycleGraph (2 * k + 1)).Walk (f a) (f a) := (p'.map f).copy rfl hfab.symm
    have hqlen : q.length = 2 * k - 1 := by simp [q, p', hplen]
    exact no_short_odd_closed_walk_cycleGraph hk q (by rw [hqlen]; omega) (by rw [hqlen]; omega)
  rcases hdup with h01 | h12 | h20
  · exact hcontra v0 v1 (by dsimp [v0]; omega) (by dsimp [v0, v1]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]) h01
  · exact hcontra v1 v2 (by dsimp [v1]; omega) (by dsimp [v1, v2]; rw [show 2 * k - 1 + (2 * k - 1) = 4 * k - 2 by omega, Nat.mod_eq_of_lt (by omega)]) h12
  · exact hcontra v2 v0 (by dsimp [v2]; omega) (by dsimp [v2, v0]; rw [show 4 * k - 2 + (2 * k - 1) = 6 * k - 3 by omega, Nat.mod_self]) h20

/-! ### Headline Sharpness Theorems -/

/-- **General Odd-Cycle MAD Barrier (`odd_cycle_mad_barrier_proof`):**
For every `k ≥ 1`, there exists a subcubic graph `G` on `Fin (6 * k - 2)` of girth `≥ 2 * k + 1`,
with exact maximum average degree `6k / (3k - 1)`, that admits no homomorphism to `cycleGraph (2 * k + 1)`. -/
theorem odd_cycle_mad_barrier_proof (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (6 * k - 2)),
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth ∧
      (∀ v, G.degree v ≤ 3) ∧
      (∀ S : Finset (Fin (6 * k - 2)), S.Nonempty →
        (3 * k - 1) * (G.induce (S : Set (Fin (6 * k - 2)))).edgeFinset.card ≤ 3 * k * S.card) ∧
      (3 * k - 1) * G.edgeFinset.card = 3 * k * Fintype.card (Fin (6 * k - 2)) ∧
      IsEmpty (G →g cycleGraph (2 * k + 1)) := by
  refine ⟨barrierGraph k hk, barrierGraph_egirth_ge hk, ?_, ?_, ?_, barrierGraph_no_hom hk⟩
  · intro v; convert barrierGraph_degree_le_three hk v
  · intro S _; convert barrier_induce_weight_bound hk S
  · have h1 : (3 * k - 1) * (6 * k) = 3 * k * Fintype.card (Fin (6 * k - 2)) := by
      rw [Fintype.card_fin]
      zify [hk, show 1 ≤ 3 * k by omega, show 2 ≤ 6 * k by omega]
      ring
    rw [← h1]
    congr 1
    convert barrierGraph_card_edges hk

/-- **Sharpness of `12/5` for `C_5`-homomorphisms (`twelve_fifths_sharp_proof`):**
There exists a subcubic triangle-free graph `G` on `Fin 10` with girth `≥ 5`, exact maximum
average degree `12/5` (`12` edges on `10` vertices, and `5 * e(G[S]) ≤ 6 * |S|` for every `S`),
that admits no homomorphism to `cycleGraph 5`. -/
theorem twelve_fifths_sharp_proof :
    ∃ G : SimpleGraph (Fin 10),
      G.CliqueFree 3 ∧
      (5 : ℕ∞) ≤ G.egirth ∧
      (∀ v, G.degree v ≤ 3) ∧
      (∀ S : Finset (Fin 10), S.Nonempty →
        5 * (G.induce (S : Set (Fin 10))).edgeFinset.card ≤ 6 * S.card) ∧
      5 * G.edgeFinset.card = 6 * Fintype.card (Fin 10) ∧
      IsEmpty (G →g cycleGraph 5) := by
  obtain ⟨G, hgirth, hdeg, hmad, heq, hno⟩ := odd_cycle_mad_barrier_proof 2 (by omega)
  refine ⟨G, ?_, hgirth, hdeg, hmad, heq, hno⟩
  -- Girth ≥ 5 implies CliqueFree 3!
  intro S hS
  obtain ⟨hcliq, hcard⟩ := hS
  obtain ⟨a, b, c, hab, hac, hbc, hSeq⟩ := Finset.card_eq_three.mp hcard
  have ha : a ∈ S := by rw [hSeq]; simp
  have hb : b ∈ S := by rw [hSeq]; simp
  have hc : c ∈ S := by rw [hSeq]; simp
  have h_ab : G.Adj a b := hcliq ha hb hab
  have h_bc : G.Adj b c := hcliq hb hc hbc
  have h_ca : G.Adj c a := hcliq hc ha hac.symm
  let tri : G.Walk a a := Walk.cons h_ab (Walk.cons h_bc (Walk.cons h_ca Walk.nil))
  have htri_cyc : tri.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [tri], ?_⟩
    · rw [Walk.isTrail_def]
      simp [tri, hab, hac, hbc, hab.symm, hac.symm]
    · simp [tri, hbc, hab.symm, hac.symm]
  have hle : ((5 : ℕ) : ℕ∞) ≤ ((3 : ℕ) : ℕ∞) := SimpleGraph.le_egirth.mp hgirth a tri htri_cyc
  exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

end PentagonThreeCycle
