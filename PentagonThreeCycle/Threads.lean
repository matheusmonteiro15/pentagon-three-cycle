module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import PentagonThreeCycle.Brooks

/-!
# Odd-Cycle Walk Reachability and Maximal Thread Decomposition

Shared infrastructure for sparse graph homomorphisms to odd cycles $C_{2k+1}$:

1. **Odd-cycle walk reachability (`WalkOfLen`):** Exact modular characterization of walks of
   length $L$ in `cycleGraph (2 * k + 1)` for all $k \ge 1$, giving exact forbidden-colour counts
   ($2k - L$ for $L \le 2k$), full reachability for $L \ge 2k$, absence of short odd closed walks,
   and homomorphisms from cycles of even length or length $\ge 2k + 1$.
2. **Maximal thread decomposition:** For any connected finite graph $G$ with $\delta(G) \ge 2$ and
   nonempty $V_{\ge 3} = \{v \mid \deg(v) \ge 3\}$, every dart $(u, y)$ out of $V_{\ge 3}$ traces
   a unique maximal path of internal degree-$2$ vertices to another dart `otherDart G u y` at
   `otherEnd G u y ∈ V3 G`. We prove the involution laws, the exact counting identity
   `2 * |V2| = ∑_{u ∈ V3} ∑_{y ∈ N(u)} tLen u y`, and the general thread-extension lemma
   `extend_from_X`.
-/

@[expose] public section

open SimpleGraph

namespace PentagonThreeCycle

/-! ### Part 1: Walk reachability in `cycleGraph (2 * k + 1)` -/

/-- Cancellation of an additive constant modulo `n`. -/
lemma mod_add_right_cancel {n a b c : ℕ} (h : (a + c) % n = (b + c) % n) : a % n = b % n :=
  Nat.ModEq.add_right_cancel' c h

/-- Cancellation of an additive constant on the left modulo `n`. -/
lemma mod_add_left_cancel {n a b c : ℕ} (h : (c + a) % n = (c + b) % n) : a % n = b % n :=
  Nat.ModEq.add_left_cancel' c h

/-- Multiplication by `2` modulo `2 * k + 1` is injective on `0 .. 2 * k`. -/
lemma mul_two_mod_odd_inj {k x y : ℕ} (hx : x < 2 * k + 1) (hy : y < 2 * k + 1)
    (h : (2 * x) % (2 * k + 1) = (2 * y) % (2 * k + 1)) : x = y := by
  have hmod_ge : ∀ z < 2 * k + 1, ¬ (2 * z < 2 * k + 1) →
      (2 * z) % (2 * k + 1) = 2 * z - (2 * k + 1) := by
    intro z hz hge
    have hz2 : 2 * z - (2 * k + 1) < 2 * k + 1 := by omega
    have hsplit : 2 * z = (2 * z - (2 * k + 1)) + (2 * k + 1) := by omega
    conv_lhs => rw [hsplit]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hz2]
  by_cases hx1 : 2 * x < 2 * k + 1 <;> by_cases hy1 : 2 * y < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at h; omega
  · rw [Nat.mod_eq_of_lt hx1, hmod_ge y hy hy1] at h; omega
  · rw [hmod_ge x hx hx1, Nat.mod_eq_of_lt hy1] at h; omega
  · rw [hmod_ge x hx hx1, hmod_ge y hy hy1] at h; omega

/-- Modular adjacency characterization in `cycleGraph (2 * k + 1)` for `k ≥ 1`. -/
lemma cycleGraph_odd_adj_iff {k : ℕ} (hk : 1 ≤ k) {a b : Fin (2 * k + 1)} :
    (cycleGraph (2 * k + 1)).Adj a b ↔
      b.val = (a.val + 1) % (2 * k + 1) ∨ b.val = (a.val + 2 * k) % (2 * k + 1) := by
  have hn2 : 2 ≤ 2 * k + 1 := by omega
  rw [SimpleGraph.cycleGraph_adj', fin_sub_val_eq_one_iff_prev hn2 a b,
    fin_sub_val_eq_one_iff hn2 b a, or_comm]
  have h : a.val + (2 * k + 1) - 1 = a.val + 2 * k := by omega
  rw [h]

/-- There exists a walk of length `L` from `a` to `b` in `cycleGraph (2 * k + 1)`. -/
def WalkOfLen (k L : ℕ) (a b : Fin (2 * k + 1)) : Prop :=
  ∃ p : (cycleGraph (2 * k + 1)).Walk a b, p.length = L

lemma walkOfLen_zero {k : ℕ} {a b : Fin (2 * k + 1)} :
    WalkOfLen k 0 a b ↔ a = b := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact ⟨.nil, rfl⟩

lemma walkOfLen_succ {k L : ℕ} {a b : Fin (2 * k + 1)} :
    WalkOfLen k (L + 1) a b ↔
      ∃ c, (cycleGraph (2 * k + 1)).Adj a c ∧ WalkOfLen k L c b := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons hadj q => exact ⟨_, hadj, q, by simpa using hp⟩
  · rintro ⟨c, hadj, q, hq⟩
    exact ⟨.cons hadj q, by simp [hq]⟩

lemma walkOfLen_one {k : ℕ} {a b : Fin (2 * k + 1)} :
    WalkOfLen k 1 a b ↔ (cycleGraph (2 * k + 1)).Adj a b := by
  rw [walkOfLen_succ]
  simp [walkOfLen_zero]

lemma walkOfLen_symm {k L : ℕ} {a b : Fin (2 * k + 1)} :
    WalkOfLen k L a b → WalkOfLen k L b a := by
  rintro ⟨p, hp⟩
  exact ⟨p.reverse, by simp [hp]⟩

/-- Exact modular arithmetic characterization of walks of length `L` in `cycleGraph (2 * k + 1)`. -/
theorem walkOfLen_iff {k L : ℕ} (hk : 1 ≤ k) (a b : Fin (2 * k + 1)) :
    WalkOfLen k L a b ↔
      ∃ j ≤ L, (a.val + 2 * j) % (2 * k + 1) = (b.val + L) % (2 * k + 1) := by
  induction L generalizing a with
  | zero =>
    rw [walkOfLen_zero]
    constructor
    · rintro rfl; exact ⟨0, le_rfl, by simp⟩
    · rintro ⟨j, hj, hmod⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [mul_zero, add_zero] at hmod
      rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
      exact Fin.ext hmod
  | succ L ih =>
    rw [walkOfLen_succ]
    constructor
    · rintro ⟨c, hadj, hwalk⟩
      obtain ⟨j, hj, hmod⟩ := (ih c).mp hwalk
      rw [cycleGraph_odd_adj_iff hk] at hadj
      rcases hadj with hc | hc
      · refine ⟨j + 1, by omega, ?_⟩
        have h1 : (a.val + 2 * (j + 1)) ≡ (c.val + 2 * j) + 1 [MOD (2 * k + 1)] := by
          have hc' : (a.val + 1) ≡ c.val [MOD (2 * k + 1)] := by
            show (a.val + 1) % (2 * k + 1) = c.val % (2 * k + 1)
            rw [Nat.mod_eq_of_lt c.isLt, hc]
          have hadd := hc'.add_right (2 * j + 1)
          have hl : a.val + 1 + (2 * j + 1) = a.val + 2 * (j + 1) := by omega
          have hr : c.val + (2 * j + 1) = c.val + 2 * j + 1 := by omega
          rwa [hl, hr] at hadd
        have h2 : (c.val + 2 * j) + 1 ≡ (b.val + L) + 1 [MOD (2 * k + 1)] :=
          Nat.ModEq.add_right 1 hmod
        exact h1.trans (by simpa [Nat.add_assoc] using h2)
      · refine ⟨j, by omega, ?_⟩
        have h1 : (a.val + 2 * j) ≡ (c.val + 2 * j) + 1 [MOD (2 * k + 1)] := by
          have hc' : (a.val + 2 * k) ≡ c.val [MOD (2 * k + 1)] := by
            show (a.val + 2 * k) % (2 * k + 1) = c.val % (2 * k + 1)
            rw [Nat.mod_eq_of_lt c.isLt, hc]
          have hadd := hc'.add_right (2 * j + 1)
          have hl : a.val + 2 * k + (2 * j + 1) = (a.val + 2 * j) + (2 * k + 1) := by omega
          have hr : c.val + (2 * j + 1) = c.val + 2 * j + 1 := by omega
          rw [hl, hr] at hadd
          exact (Nat.add_mod_right (a.val + 2 * j) (2 * k + 1)).symm.trans hadd
        have h2 : (c.val + 2 * j) + 1 ≡ (b.val + L) + 1 [MOD (2 * k + 1)] :=
          Nat.ModEq.add_right 1 hmod
        exact h1.trans (by simpa [Nat.add_assoc] using h2)
    · rintro ⟨j, hj, hmod⟩
      by_cases hj0 : j = 0
      · subst hj0
        let c : Fin (2 * k + 1) := ⟨(a.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
        refine ⟨c, (cycleGraph_odd_adj_iff hk).mpr (Or.inr rfl), (ih c).mpr ⟨0, by omega, ?_⟩⟩
        have hc' : c.val ≡ a.val + 2 * k [MOD (2 * k + 1)] := Nat.mod_modEq _ _
        have hstep : (c.val + 2 * 0) + 1 ≡ a.val + 2 * 0 [MOD (2 * k + 1)] := by
          have h1 := hc'.add_right 1
          have h2 : a.val + 2 * k + 1 = a.val + (2 * k + 1) := by omega
          simp only [mul_zero, add_zero]
          rw [h2] at h1
          exact h1.trans (Nat.add_mod_right a.val (2 * k + 1))
        have hmod' : a.val + 2 * 0 ≡ (b.val + L) + 1 [MOD (2 * k + 1)] := by
          show (a.val + 2 * 0) % (2 * k + 1) = (b.val + L + 1) % (2 * k + 1)
          rwa [Nat.add_assoc]
        exact mod_add_right_cancel (hstep.trans hmod')
      · let c : Fin (2 * k + 1) := ⟨(a.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
        refine ⟨c, (cycleGraph_odd_adj_iff hk).mpr (Or.inl rfl), (ih c).mpr ⟨j - 1, by omega, ?_⟩⟩
        have hc' : c.val ≡ a.val + 1 [MOD (2 * k + 1)] := Nat.mod_modEq _ _
        have hstep : (c.val + 2 * (j - 1)) + 1 ≡ a.val + 2 * j [MOD (2 * k + 1)] := by
          have h1 := hc'.add_right (2 * (j - 1) + 1)
          have hl : c.val + (2 * (j - 1) + 1) = (c.val + 2 * (j - 1)) + 1 := by omega
          have hr : a.val + 1 + (2 * (j - 1) + 1) = a.val + 2 * j := by omega
          rwa [hl, hr] at h1
        have hmod' : a.val + 2 * j ≡ (b.val + L) + 1 [MOD (2 * k + 1)] := by
          show (a.val + 2 * j) % (2 * k + 1) = (b.val + L + 1) % (2 * k + 1)
          rwa [Nat.add_assoc]
        exact mod_add_right_cancel (hstep.trans hmod')

/-- Every pair of vertices in `cycleGraph (2 * k + 1)` is joined by a walk of length `L`
whenever `2 * k ≤ L`. -/
theorem walkOfLen_of_ge {k L : ℕ} (hk : 1 ≤ k) (hL : 2 * k ≤ L) (a b : Fin (2 * k + 1)) :
    WalkOfLen k L a b := by
  rw [walkOfLen_iff hk]
  let f : Fin (2 * k + 1) → Fin (2 * k + 1) :=
    fun j => ⟨(a.val + 2 * j.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hfinj : Function.Injective f := by
    intro j₁ j₂ heq
    have hv : (a.val + 2 * j₁.val) % (2 * k + 1) = (a.val + 2 * j₂.val) % (2 * k + 1) :=
      congrArg Fin.val heq
    exact Fin.ext (mul_two_mod_odd_inj j₁.isLt j₂.isLt (mod_add_left_cancel hv))
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  obtain ⟨j, hj⟩ := hfsurj ⟨(b.val + L) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  exact ⟨j.val, by omega, congrArg Fin.val hj⟩

/-- For `L ≤ 2 * k`, exactly `L + 1` vertices of `cycleGraph (2 * k + 1)` are reachable from `a`
by a walk of length `L`. -/
theorem card_walkOfLen {k L : ℕ} (hk : 1 ≤ k) (hL : L ≤ 2 * k) (a : Fin (2 * k + 1))
    [DecidablePred (WalkOfLen k L a)] :
    (Finset.univ.filter (fun b => WalkOfLen k L a b)).card = L + 1 := by
  let phi : ℕ → Fin (2 * k + 1) := fun j =>
    ⟨(a.val + 2 * j + (2 * k + 1 - L)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hset : Finset.univ.filter (fun b => WalkOfLen k L a b) = (Finset.range (L + 1)).image phi := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range,
      walkOfLen_iff hk]
    constructor
    · rintro ⟨j, hj, hmod⟩
      refine ⟨j, by omega, Fin.ext ?_⟩
      show (a.val + 2 * j + (2 * k + 1 - L)) % (2 * k + 1) = b.val
      have h1 : a.val + 2 * j + (2 * k + 1 - L) ≡ b.val + L + (2 * k + 1 - L) [MOD (2 * k + 1)] :=
        Nat.ModEq.add_right (2 * k + 1 - L) hmod
      have h2 : b.val + L + (2 * k + 1 - L) = b.val + (2 * k + 1) := by omega
      have h3 : (a.val + 2 * j + (2 * k + 1 - L)) % (2 * k + 1) = b.val % (2 * k + 1) := by
        rw [h2] at h1
        exact h1.trans (Nat.add_mod_right b.val (2 * k + 1))
      rwa [Nat.mod_eq_of_lt b.isLt] at h3
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, by omega, ?_⟩
      show (a.val + 2 * j) % (2 * k + 1) =
        ((a.val + 2 * j + (2 * k + 1 - L)) % (2 * k + 1) + L) % (2 * k + 1)
      have h1 : (a.val + 2 * j + (2 * k + 1 - L)) % (2 * k + 1) + L ≡
          (a.val + 2 * j + (2 * k + 1 - L)) + L [MOD (2 * k + 1)] :=
        (Nat.mod_modEq _ _).add_right L
      have h2 : a.val + 2 * j + (2 * k + 1 - L) + L = (a.val + 2 * j) + (2 * k + 1) := by omega
      rw [h2] at h1
      exact (h1.trans (Nat.add_mod_right (a.val + 2 * j) (2 * k + 1))).symm
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  have hj1 : j₁ < 2 * k + 1 := by have := Finset.mem_range.mp hj₁; omega
  have hj2 : j₂ < 2 * k + 1 := by have := Finset.mem_range.mp hj₂; omega
  have hv : (a.val + 2 * j₁ + (2 * k + 1 - L)) % (2 * k + 1) =
      (a.val + 2 * j₂ + (2 * k + 1 - L)) % (2 * k + 1) := congrArg Fin.val heq
  exact mul_two_mod_odd_inj hj1 hj2 (mod_add_left_cancel (mod_add_right_cancel hv))

/-- For `L ≤ 2 * k`, exactly `2 * k - L` colours in `cycleGraph (2 * k + 1)` are forbidden from
being at walk-length `L` from `a`. -/
theorem card_not_walkOfLen {k L : ℕ} (hk : 1 ≤ k) (hL : L ≤ 2 * k) (a : Fin (2 * k + 1))
    [DecidablePred (WalkOfLen k L a)] :
    (Finset.univ.filter (fun b => ¬ WalkOfLen k L a b)).card = 2 * k - L := by
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun b => WalkOfLen k L a b)
  rw [card_walkOfLen hk hL a, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- No vertex in `cycleGraph (2 * k + 1)` has a closed walk of odd length strictly less than
`2 * k + 1`. -/
theorem not_walkOfLen_self_odd {k L : ℕ} (hk : 1 ≤ k) (hodd : Odd L) (hL : L < 2 * k + 1)
    (a : Fin (2 * k + 1)) : ¬ WalkOfLen k L a a := by
  rw [walkOfLen_iff hk]
  rintro ⟨j, hj, hmod⟩
  obtain ⟨m, rfl⟩ := hodd
  have h3 : (2 * j) % (2 * k + 1) = (2 * m + 1) % (2 * k + 1) := mod_add_left_cancel hmod
  rw [Nat.mod_eq_of_lt (by omega : 2 * m + 1 < 2 * k + 1)] at h3
  by_cases hlt : 2 * j < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hlt] at h3; omega
  · have hlt2 : 2 * j - (2 * k + 1) < 2 * k + 1 := by omega
    have hmod2 : (2 * j) % (2 * k + 1) = 2 * j - (2 * k + 1) := by
      have hsplit : 2 * j = (2 * j - (2 * k + 1)) + (2 * k + 1) := by omega
      conv_lhs => rw [hsplit]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod2] at h3
    omega

/-- Every vertex in `cycleGraph (2 * k + 1)` has a closed walk of length `L` whenever `L` is even
or `2 * k + 1 ≤ L`. -/
theorem walkOfLen_self_of_even_or_ge {k L : ℕ} (hk : 1 ≤ k) (hL : Even L ∨ 2 * k + 1 ≤ L)
    (a : Fin (2 * k + 1)) : WalkOfLen k L a a := by
  rcases hL with ⟨m, rfl⟩ | hge
  · rw [walkOfLen_iff hk]
    exact ⟨m, by omega, by congr 1; omega⟩
  · exact walkOfLen_of_ge hk (by omega) a a

/-- Every cycle graph `cycleGraph m` (`m ≥ 3`) with `Even m` or `2 * k + 1 ≤ m` admits a
homomorphism to `cycleGraph (2 * k + 1)`. -/
theorem hom_cycleGraph_odd_of_even_or_ge {k m : ℕ} (hk : 1 ≤ k) (hm : 3 ≤ m)
    (hpar : Even m ∨ 2 * k + 1 ≤ m) :
    Nonempty (cycleGraph m →g cycleGraph (2 * k + 1)) := by
  obtain ⟨p, hp⟩ := walkOfLen_self_of_even_or_ge hk hpar (0 : Fin (2 * k + 1))
  refine ⟨⟨fun i => p.getVert i.val, fun {u v} hadj => ?_⟩⟩
  have hn2 : 2 ≤ m := by omega
  rw [SimpleGraph.cycleGraph_adj', fin_sub_val_eq_one_iff hn2, fin_sub_val_eq_one_iff hn2] at hadj
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  rcases hadj with h | h
  · by_cases hlt : v.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at h
      rw [h]
      exact (p.adj_getVert_succ (by omega)).symm
    · have hve : v.val + 1 = m := by omega
      rw [hve, Nat.mod_self] at h
      have h0 : p.getVert u.val = p.getVert (v.val + 1) := by
        rw [h, hve, ← hp, Walk.getVert_zero, Walk.getVert_length]
      rw [h0]
      exact (p.adj_getVert_succ (by omega)).symm
  · by_cases hlt : u.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at h
      rw [h]
      exact p.adj_getVert_succ (by omega)
    · have hue : u.val + 1 = m := by omega
      rw [hue, Nat.mod_self] at h
      have h0 : p.getVert v.val = p.getVert (u.val + 1) := by
        rw [h, hue, ← hp, Walk.getVert_zero, Walk.getVert_length]
      rw [h0]
      exact p.adj_getVert_succ (by omega)

/-! #### Specializations to `cycleGraph 5` (`k = 2`) -/

lemma walkOfLen_C5_one (a b : Fin 5) : WalkOfLen 2 1 a b ↔ (cycleGraph 5).Adj a b :=
  walkOfLen_one

lemma walkOfLen_C5_two (a b : Fin 5) : WalkOfLen 2 2 a b ↔ ¬ (cycleGraph 5).Adj a b := by
  rw [walkOfLen_iff (by omega : 1 ≤ 2), cycleGraph_odd_adj_iff (by omega : 1 ≤ 2)]
  revert a b
  decide

lemma walkOfLen_C5_three (a b : Fin 5) : WalkOfLen 2 3 a b ↔ a ≠ b := by
  rw [walkOfLen_iff (by omega : 1 ≤ 2)]
  revert a b
  decide

lemma walkOfLen_C5_ge_four {L : ℕ} (hL : 4 ≤ L) (a b : Fin 5) : WalkOfLen 2 L a b :=
  walkOfLen_of_ge (by omega : 1 ≤ 2) hL a b

/-! ### Part 2: Maximal thread decomposition for finite graphs with `δ ≥ 2` -/

/-- Vertices of degree at least `3`. -/
def V3 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => 3 ≤ G.degree v)

/-- Vertices of degree exactly `2`. -/
def V2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => G.degree v = 2)

lemma mem_V3 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} :
    v ∈ V3 G ↔ 3 ≤ G.degree v := by simp [V3]

lemma mem_V2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} :
    v ∈ V2 G ↔ G.degree v = 2 := by simp [V2]

lemma disjoint_V2_V3 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (V2 G) (V3 G) := by
  rw [Finset.disjoint_left]
  intro v hv2 hv3
  rw [mem_V2] at hv2; rw [mem_V3] at hv3; omega

lemma union_V2_V3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v) : V2 G ∪ V3 G = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_V2, mem_V3, Finset.mem_univ, iff_true]
  have := hδ v; omega

lemma card_V2_add_card_V3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v) :
    (V2 G).card + (V3 G).card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint (disjoint_V2_V3 G), union_V2_V3 G hδ, Finset.card_univ]

/-- Given an oriented edge `(a, b)` where `G.degree b = 2`, advance to `(b, c)` where `c ≠ a` is
the unique other neighbour of `b`; otherwise stay at `(a, b)`. -/
noncomputable def stepDeg2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × V) : V × V := by
  classical
  exact if h : G.Adj p.1 p.2 ∧ G.degree p.2 = 2 then
    have hne : ((G.neighborFinset p.2).erase p.1).Nonempty := by
      rw [← Finset.card_pos,
        Finset.card_erase_of_mem ((G.mem_neighborFinset p.2 p.1).mpr h.1.symm),
        G.card_neighborFinset_eq_degree, h.2]
      omega
    (p.2, hne.choose)
  else p

/-- The `i`-th oriented edge along the deterministic thread walk starting from `(u, y)`. -/
noncomputable def threadPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u y : V) (i : ℕ) : V × V :=
  (stepDeg2 G)^[i] (u, y)

lemma stepDeg2_of_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V}
    (hab : G.Adj a b) (hb : G.degree b = 2) :
    (stepDeg2 G (a, b)).1 = b ∧
    G.Adj b (stepDeg2 G (a, b)).2 ∧
    (stepDeg2 G (a, b)).2 ≠ a ∧
    G.neighborFinset b = {a, (stepDeg2 G (a, b)).2} := by
  classical
  have hcond : G.Adj a b ∧ G.degree b = 2 := ⟨hab, hb⟩
  have hspec : (stepDeg2 G (a, b)).2 ∈ (G.neighborFinset b).erase a ∧ (stepDeg2 G (a, b)).1 = b := by
    unfold stepDeg2
    simp only [hcond, and_self, ↓reduceDIte, and_true]
    exact Classical.choose_spec _
  have hadj : G.Adj b (stepDeg2 G (a, b)).2 :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hspec.1)
  have hne : (stepDeg2 G (a, b)).2 ≠ a := (Finset.mem_erase.mp hspec.1).1
  have hnb : G.neighborFinset b = {a, (stepDeg2 G (a, b)).2} := by
    have hsub : ({a, (stepDeg2 G (a, b)).2} : Finset V) ⊆ G.neighborFinset b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hab.symm
      · exact (G.mem_neighborFinset _ _).mpr hadj
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [G.card_neighborFinset_eq_degree, hb, Finset.card_pair hne.symm])).symm
  exact ⟨hspec.2, hadj, hne, hnb⟩

lemma stepDeg2_eq_of_adj_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b c : V}
    (hab : G.Adj a b) (hb : G.degree b = 2) (hbc : G.Adj b c) (hca : c ≠ a) :
    stepDeg2 G (a, b) = (b, c) := by
  obtain ⟨h1, _, _, hnb⟩ := stepDeg2_of_deg2 G hab hb
  have hc : c ∈ G.neighborFinset b := (G.mem_neighborFinset _ _).mpr hbc
  rw [hnb] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | hEq
  · exact absurd rfl hca
  · exact Prod.ext h1 hEq.symm

lemma threadPair_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u y : V) :
    threadPair G u y 0 = (u, y) := rfl

lemma threadPair_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u y : V) (i : ℕ) :
    threadPair G u y (i + 1) = stepDeg2 G (threadPair G u y i) :=
  Function.iterate_succ_apply' (stepDeg2 G) i (u, y)

lemma threadPair_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u y : V} (huy : G.Adj u y) (i : ℕ) :
    G.Adj (threadPair G u y i).1 (threadPair G u y i).2 := by
  induction i with
  | zero => exact huy
  | succ i ih =>
    rw [threadPair_succ]
    by_cases h2 : G.degree (threadPair G u y i).2 = 2
    · obtain ⟨h1, h2', _, _⟩ := stepDeg2_of_deg2 G ih h2
      rwa [h1]
    · unfold stepDeg2
      simp only [ih, h2, and_false, ↓reduceDIte]

/-- Starting from a dart `(u, y)` with `u ∈ V3 G` in a graph with `δ(G) ≥ 2`, the deterministic
thread walk hits a vertex of degree at least `3` in finitely many steps. -/
lemma threadPair_hits_V3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) :
    ∃ s : ℕ, 3 ≤ G.degree (threadPair G u y s).2 := by
  classical
  by_contra h
  push Not at h
  have hdeg2 : ∀ i, G.degree (threadPair G u y i).2 = 2 := fun i => by
    have := hδ (threadPair G u y i).2; have := h i; omega
  let g : ℕ → V := fun i => (threadPair G u y i).2
  have hg_step : ∀ i, (threadPair G u y (i + 1)).1 = g i ∧
      G.Adj (g i) (g (i + 1)) ∧ g (i + 1) ≠ (threadPair G u y i).1 := by
    intro i
    obtain ⟨h1, h2, h3, _⟩ := stepDeg2_of_deg2 G (threadPair_adj G huy i) (hdeg2 i)
    have hs1 : (threadPair G u y (i + 1)).1 = (stepDeg2 G (threadPair G u y i)).1 :=
      congrArg Prod.fst (threadPair_succ G u y i)
    have hs2 : g (i + 1) = (stepDeg2 G (threadPair G u y i)).2 :=
      congrArg Prod.snd (threadPair_succ G u y i)
    exact ⟨hs1.trans h1, hs2.symm ▸ h2, hs2.symm ▸ h3⟩
  have hg_adj : ∀ i, G.Adj (g i) (g (i + 1)) := fun i => (hg_step i).2.1
  have hg_noback : ∀ i, g (i + 2) ≠ g i := by
    intro i
    have h1 := (hg_step (i + 1)).2.2
    rw [(hg_step i).1] at h1
    exact h1
  have hg_ne_u : ∀ i, g i ≠ u := by
    intro i heq
    have := hdeg2 i
    change G.degree (g i) = 2 at this
    rw [heq] at this
    omega
  have hrep : ∃ p, ∃ j < p, g j = g p := by
    have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card V + 1) => g i.val) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.val, a.val, hlt, hab⟩
    · exact ⟨a.val, b.val, hgt, hab.symm⟩
  let p := Nat.find hrep
  obtain ⟨j, hjp, hgjp⟩ := Nat.find_spec hrep
  have hgjp' : g j = g p := hgjp
  have hp_min : ∀ a b, a < b → b < p → g a ≠ g b := fun a b hab hbp heq =>
    Nat.find_min hrep hbp ⟨a, hab, heq⟩
  have hge3 : 3 ≤ p - j := by
    by_contra hlt
    have : p - j = 1 ∨ p - j = 2 := by omega
    rcases this with h1 | h2
    · have hp1 : p = j + 1 := by omega
      rw [hp1] at hgjp'
      exact G.ne_of_adj (hg_adj j) hgjp'
    · have hp2 : p = j + 2 := by omega
      rw [hp2] at hgjp'
      exact hg_noback j hgjp'.symm
  by_cases hj0 : j = 0
  · subst hj0
    have hn1 : u ∈ G.neighborFinset (g 0) := (G.mem_neighborFinset _ _).mpr huy.symm
    have hn2 : g 1 ∈ G.neighborFinset (g 0) := (G.mem_neighborFinset _ _).mpr (hg_adj 0)
    have hn3 : g (p - 1) ∈ G.neighborFinset (g 0) := by
      rw [G.mem_neighborFinset, hgjp]
      have : p - 1 + 1 = p := by omega
      exact (this ▸ hg_adj (p - 1)).symm
    have h12 : u ≠ g 1 := (hg_ne_u 1).symm
    have h13 : u ≠ g (p - 1) := (hg_ne_u (p - 1)).symm
    have h23 : g 1 ≠ g (p - 1) := hp_min 1 (p - 1) (by omega) (by omega)
    have hsub : ({u, g 1, g (p - 1)} : Finset V) ⊆ G.neighborFinset (g 0) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u, g 1, g (p - 1)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have hle := Finset.card_le_card hsub
    have hd0 : G.degree (g 0) = 2 := hdeg2 0
    rw [hcard3, G.card_neighborFinset_eq_degree, hd0] at hle
    omega
  · have hn1 : g (j - 1) ∈ G.neighborFinset (g j) := by
      rw [G.mem_neighborFinset]
      have : j - 1 + 1 = j := by omega
      exact (this ▸ hg_adj (j - 1)).symm
    have hn2 : g (j + 1) ∈ G.neighborFinset (g j) := (G.mem_neighborFinset _ _).mpr (hg_adj j)
    have hn3 : g (p - 1) ∈ G.neighborFinset (g j) := by
      rw [G.mem_neighborFinset, hgjp]
      have : p - 1 + 1 = p := by omega
      exact (this ▸ hg_adj (p - 1)).symm
    have h12 : g (j - 1) ≠ g (j + 1) := hp_min (j - 1) (j + 1) (by omega) (by omega)
    have h13 : g (j - 1) ≠ g (p - 1) := hp_min (j - 1) (p - 1) (by omega) (by omega)
    have h23 : g (j + 1) ≠ g (p - 1) := hp_min (j + 1) (p - 1) (by omega) (by omega)
    have hsub : ({g (j - 1), g (j + 1), g (p - 1)} : Finset V) ⊆ G.neighborFinset (g j) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({g (j - 1), g (j + 1), g (p - 1)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have hle := Finset.card_le_card hsub
    have hdj : G.degree (g j) = 2 := hdeg2 j
    rw [hcard3, G.card_neighborFinset_eq_degree, hdj] at hle
    omega

/-- Number of internal degree-`2` vertices on the maximal thread leaving `u` via neighbour `y`. -/
noncomputable def tLen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u y : V) : ℕ := by
  classical
  exact if h : ∃ s, 3 ≤ G.degree (threadPair G u y s).2 then Nat.find h else 0

/-- The far endpoint (`∈ V3 G`) of the maximal thread leaving `u` via neighbour `y`. -/
noncomputable def otherEnd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u y : V) : V :=
  (threadPair G u y (tLen G u y)).2

/-- The last vertex before `otherEnd` on the maximal thread leaving `u` via `y`. -/
noncomputable def otherPrev {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u y : V) : V :=
  (threadPair G u y (tLen G u y)).1

/-- The opposite dart `(v, w_s)` of the maximal thread leaving `(u, y)`. -/
noncomputable def otherDart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u y : V) : V × V :=
  (otherEnd G u y, otherPrev G u y)

/-- The ordered list of `tLen G u y` internal degree-`2` vertices on the thread from `(u, y)`. -/
noncomputable def threadInternals {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u y : V) : List V :=
  (List.range (tLen G u y)).map (fun i => (threadPair G u y i).2)

lemma tLen_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) :
    3 ≤ G.degree (otherEnd G u y) ∧
    ∀ i < tLen G u y, G.degree (threadPair G u y i).2 = 2 := by
  classical
  have hex := threadPair_hits_V3 G hδ hu huy
  have ht : tLen G u y = Nat.find hex := by unfold tLen; simp [hex]
  refine ⟨by rw [otherEnd, ht]; exact Nat.find_spec hex, fun i hi => ?_⟩
  rw [ht] at hi
  have hlt := Nat.find_min hex hi
  have := hδ (threadPair G u y i).2
  omega

lemma tLen_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) :
    tLen G u y = 0 ↔ 3 ≤ G.degree y := by
  obtain ⟨hEnd, hInt⟩ := tLen_spec G hδ hu huy
  constructor
  · intro h0
    rw [otherEnd, h0, threadPair_zero] at hEnd
    exact hEnd
  · intro hy3
    by_contra hne
    have h2 := hInt 0 (by omega)
    rw [threadPair_zero] at h2
    change G.degree y = 2 at h2
    omega

lemma otherDart_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u y : V} (huy : G.Adj u y) :
    G.Adj (otherEnd G u y) (otherPrev G u y) :=
  (threadPair_adj G huy (tLen G u y)).symm

lemma threadPair_fst_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) {i : ℕ} (hi : i < tLen G u y) :
    (threadPair G u y (i + 1)).1 = (threadPair G u y i).2 := by
  rw [threadPair_succ]
  exact (stepDeg2_of_deg2 G (threadPair_adj G huy i)
    ((tLen_spec G hδ hu huy).2 i hi)).1

lemma threadPair_snd_ne_fst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) {i : ℕ} (hi : i < tLen G u y) :
    (threadPair G u y (i + 1)).2 ≠ (threadPair G u y i).1 := by
  rw [threadPair_succ]
  exact (stepDeg2_of_deg2 G (threadPair_adj G huy i)
    ((tLen_spec G hδ hu huy).2 i hi)).2.2.1

/-- Walking from `otherDart G u y` traces the exact reversed sequence of oriented edges. -/
lemma threadPair_otherDart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) :
    ∀ i ≤ tLen G u y,
      threadPair G (otherEnd G u y) (otherPrev G u y) i =
        ((threadPair G u y (tLen G u y - i)).2, (threadPair G u y (tLen G u y - i)).1) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [threadPair_zero, otherEnd, otherPrev]
  | succ i ih =>
    intro hi
    rw [threadPair_succ, ih (by omega)]
    set r := tLen G u y - (i + 1)
    have hr_lt : r < tLen G u y := by omega
    have hr_succ : tLen G u y - i = r + 1 := by omega
    rw [hr_succ]
    have hfst : (threadPair G u y (r + 1)).1 = (threadPair G u y r).2 :=
      threadPair_fst_succ G hδ hu huy hr_lt
    have hdeg2 : G.degree (threadPair G u y r).2 = 2 :=
      (tLen_spec G hδ hu huy).2 r hr_lt
    have hadj_ba : G.Adj (threadPair G u y (r + 1)).2 (threadPair G u y r).2 := by
      rw [← hfst]; exact (threadPair_adj G huy (r + 1)).symm
    have hadj_ac : G.Adj (threadPair G u y r).2 (threadPair G u y r).1 :=
      (threadPair_adj G huy r).symm
    have hne : (threadPair G u y r).1 ≠ (threadPair G u y (r + 1)).2 :=
      (threadPair_snd_ne_fst G hδ hu huy hr_lt).symm
    rw [hfst]
    exact stepDeg2_eq_of_adj_ne G hadj_ba hdeg2 hadj_ac hne

lemma tLen_otherDart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) :
    tLen G (otherEnd G u y) (otherPrev G u y) = tLen G u y := by
  have hrev := threadPair_otherDart G hδ hu huy
  have hEnd3 := (tLen_spec G hδ hu huy).1
  have hAdj := otherDart_adj G huy
  have hspec := tLen_spec G hδ hEnd3 hAdj
  set s := tLen G u y
  set s' := tLen G (otherEnd G u y) (otherPrev G u y)
  have hle : s' ≤ s := by
    by_contra hgt
    have hs_lt : s < s' := by omega
    have h2 := hspec.2 s hs_lt
    rw [hrev s le_rfl, Nat.sub_self, threadPair_zero] at h2
    change G.degree u = 2 at h2
    omega
  have hge : s ≤ s' := by
    by_contra hlt
    have hs'_lt : s' < s := by omega
    have h3 := hspec.1
    rw [otherEnd, hrev s' hle] at h3
    change 3 ≤ G.degree (threadPair G u y (s - s')).1 at h3
    have hidx : s - s' = (s - s' - 1) + 1 := by omega
    rw [hidx, threadPair_fst_succ G hδ hu huy (by omega)] at h3
    have h2 := (tLen_spec G hδ hu huy).2 (s - s' - 1) (by omega)
    omega
  omega

lemma otherDart_otherDart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) :
    otherDart G (otherEnd G u y) (otherPrev G u y) = (u, y) := by
  have ht := tLen_otherDart G hδ hu huy
  have hrev := threadPair_otherDart G hδ hu huy (tLen G u y) le_rfl
  change ((threadPair G (otherEnd G u y) (otherPrev G u y)
      (tLen G (otherEnd G u y) (otherPrev G u y))).2,
    (threadPair G (otherEnd G u y) (otherPrev G u y)
      (tLen G (otherEnd G u y) (otherPrev G u y))).1) = (u, y)
  rw [ht, hrev, Nat.sub_self, threadPair_zero]

lemma otherDart_ne_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) :
    otherDart G u y ≠ (u, y) := by
  intro heq
  have h1 : otherEnd G u y = u := congrArg Prod.fst heq
  have h2 : otherPrev G u y = y := congrArg Prod.snd heq
  by_cases hs0 : tLen G u y = 0
  · rw [otherEnd, hs0, threadPair_zero] at h1
    exact G.ne_of_adj huy h1.symm
  · have hsym : ∀ i ≤ tLen G u y,
        threadPair G u y i =
          ((threadPair G u y (tLen G u y - i)).2, (threadPair G u y (tLen G u y - i)).1) := by
      intro i hi
      have hr := threadPair_otherDart G hδ hu huy i hi
      rwa [h1, h2] at hr
    set s := tLen G u y
    have hmid := hsym (s / 2) (by omega)
    by_cases heven : s % 2 = 0
    · have heq_idx : s - s / 2 = s / 2 := by omega
      rw [heq_idx] at hmid
      have hsame : (threadPair G u y (s / 2)).1 = (threadPair G u y (s / 2)).2 :=
        congrArg Prod.fst hmid
      exact G.ne_of_adj (threadPair_adj G huy (s / 2)) hsame
    · have heq_idx : s - s / 2 = s / 2 + 1 := by omega
      rw [heq_idx] at hmid
      have hne := threadPair_snd_ne_fst G hδ hu huy (i := s / 2) (by omega)
      exact hne (congrArg Prod.fst hmid).symm

/-- All internal vertices on a maximal thread are pairwise distinct. -/
lemma threadInternals_nodup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) :
    (threadInternals G u y).Nodup := by
  classical
  rw [threadInternals, List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hab
  rw [List.mem_range] at ha hb
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm (Ne.symm hne) (by omega)
  have hrep : ∃ p, p < tLen G u y ∧ ∃ j < p, (threadPair G u y j).2 = (threadPair G u y p).2 :=
    ⟨b, hb, a, hlt, hab⟩
  let p := Nat.find hrep
  obtain ⟨hp_lt, j, hjp, hgp⟩ := Nat.find_spec hrep
  have hp_min : ∀ x z, x < z → z < p → (threadPair G u y x).2 ≠ (threadPair G u y z).2 :=
    fun x z hxz hzp heq => Nat.find_min hrep hzp ⟨by omega, x, hxz, heq⟩
  have hspec := tLen_spec G hδ hu huy
  let g : ℕ → V := fun i => (threadPair G u y i).2
  have hgp' : g j = g p := hgp
  have hg_adj : ∀ i < tLen G u y, G.Adj (g i) (g (i + 1)) := fun i hi => by
    have h1 := threadPair_fst_succ G hδ hu huy hi
    have h2 := threadPair_adj G huy (i + 1)
    rwa [h1] at h2
  have hg_noback : ∀ i, i + 1 < tLen G u y → g (i + 2) ≠ g i := fun i hi => by
    have h1 := threadPair_snd_ne_fst G hδ hu huy hi
    rwa [threadPair_fst_succ G hδ hu huy (by omega)] at h1
  have hge3 : 3 ≤ p - j := by
    by_contra hlt3
    have : p - j = 1 ∨ p - j = 2 := by omega
    rcases this with h1 | h2
    · have hp1 : p = j + 1 := by omega
      rw [hp1] at hgp'
      exact G.ne_of_adj (hg_adj j (by omega)) hgp'
    · have hp2 : p = j + 2 := by omega
      rw [hp2] at hgp'
      exact hg_noback j (by omega) hgp'.symm
  by_cases hj0 : j = 0
  · subst hj0
    have hne_u : ∀ i < tLen G u y, g i ≠ u := fun i hi heq => by
      have := hspec.2 i hi; change G.degree (g i) = 2 at this; rw [heq] at this; omega
    have hn1 : u ∈ G.neighborFinset (g 0) := (G.mem_neighborFinset _ _).mpr huy.symm
    have hn2 : g 1 ∈ G.neighborFinset (g 0) := (G.mem_neighborFinset _ _).mpr (hg_adj 0 (by omega))
    have hn3 : g (p - 1) ∈ G.neighborFinset (g 0) := by
      rw [G.mem_neighborFinset, hgp']
      have : p - 1 + 1 = p := by omega
      exact (this ▸ hg_adj (p - 1) (by omega)).symm
    have hsub : ({u, g 1, g (p - 1)} : Finset V) ⊆ G.neighborFinset (g 0) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h12 : u ≠ g 1 := (hne_u 1 (by omega)).symm
    have h13 : u ≠ g (p - 1) := (hne_u (p - 1) (by omega)).symm
    have h23 : g 1 ≠ g (p - 1) := hp_min 1 (p - 1) (by omega) (by omega)
    have hcard3 : ({u, g 1, g (p - 1)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have hle := Finset.card_le_card hsub
    have hd0 : G.degree (g 0) = 2 := hspec.2 0 (by omega)
    rw [hcard3, G.card_neighborFinset_eq_degree, hd0] at hle
    omega
  · have hn1 : g (j - 1) ∈ G.neighborFinset (g j) := by
      rw [G.mem_neighborFinset]
      have : j - 1 + 1 = j := by omega
      exact (this ▸ hg_adj (j - 1) (by omega)).symm
    have hn2 : g (j + 1) ∈ G.neighborFinset (g j) :=
      (G.mem_neighborFinset _ _).mpr (hg_adj j (by omega))
    have hn3 : g (p - 1) ∈ G.neighborFinset (g j) := by
      rw [G.mem_neighborFinset, hgp']
      have : p - 1 + 1 = p := by omega
      exact (this ▸ hg_adj (p - 1) (by omega)).symm
    have hsub : ({g (j - 1), g (j + 1), g (p - 1)} : Finset V) ⊆ G.neighborFinset (g j) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h12 : g (j - 1) ≠ g (j + 1) := hp_min (j - 1) (j + 1) (by omega) (by omega)
    have h13 : g (j - 1) ≠ g (p - 1) := hp_min (j - 1) (p - 1) (by omega) (by omega)
    have h23 : g (j + 1) ≠ g (p - 1) := hp_min (j + 1) (p - 1) (by omega) (by omega)
    have hcard3 : ({g (j - 1), g (j + 1), g (p - 1)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have hle := Finset.card_le_card hsub
    have hdj : G.degree (g j) = 2 := hspec.2 j (by omega)
    rw [hcard3, G.card_neighborFinset_eq_degree, hdj] at hle
    omega

lemma mem_threadInternals_otherDart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y w : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) :
    w ∈ threadInternals G (otherEnd G u y) (otherPrev G u y) ↔ w ∈ threadInternals G u y := by
  have ht := tLen_otherDart G hδ hu huy
  have hrev := threadPair_otherDart G hδ hu huy
  simp only [threadInternals, List.mem_map, List.mem_range, ht]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨tLen G u y - 1 - i, by omega, ?_⟩
    rw [hrev i (by omega)]
    have hidx : tLen G u y - i = (tLen G u y - 1 - i) + 1 := by omega
    rw [hidx, threadPair_fst_succ G hδ hu huy (by omega)]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨tLen G u y - 1 - j, by omega, ?_⟩
    rw [hrev (tLen G u y - 1 - j) (by omega)]
    have hidx : tLen G u y - (tLen G u y - 1 - j) = j + 1 := by omega
    rw [hidx, threadPair_fst_succ G hδ hu huy hj]

/-- If two threads meet at the exact same oriented edge, they end at the same `otherDart`. -/
lemma otherDart_eq_of_threadPair_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u₁ y₁ u₂ y₂ : V} (hu₁ : 3 ≤ G.degree u₁) (huy₁ : G.Adj u₁ y₁)
    (hu₂ : 3 ≤ G.degree u₂) (huy₂ : G.Adj u₂ y₂)
    {i j : ℕ} (hi : i < tLen G u₁ y₁) (hj : j < tLen G u₂ y₂)
    (heq : threadPair G u₁ y₁ i = threadPair G u₂ y₂ j) :
    otherDart G u₁ y₁ = otherDart G u₂ y₂ := by
  have hshift : ∀ d, threadPair G u₁ y₁ (i + d) = threadPair G u₂ y₂ (j + d) := by
    intro d
    simp only [threadPair, Function.iterate_add_apply, add_comm i d, add_comm j d]
    exact congrArg ((stepDeg2 G)^[d]) heq
  have hs1 := tLen_spec G hδ hu₁ huy₁
  have hs2 := tLen_spec G hδ hu₂ huy₂
  have hdeq : tLen G u₁ y₁ - i = tLen G u₂ y₂ - j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h3 := hs1.1
      have h2 := hs2.2 (j + (tLen G u₁ y₁ - i)) (by omega)
      have h := hshift (tLen G u₁ y₁ - i)
      rw [show i + (tLen G u₁ y₁ - i) = tLen G u₁ y₁ by omega] at h
      rw [otherEnd, h] at h3; omega
    · have h3 := hs2.1
      have h2 := hs1.2 (i + (tLen G u₂ y₂ - j)) (by omega)
      have h := hshift (tLen G u₂ y₂ - j)
      rw [show j + (tLen G u₂ y₂ - j) = tLen G u₂ y₂ by omega] at h
      rw [otherEnd, ← h] at h3; omega
  have h := hshift (tLen G u₁ y₁ - i)
  rw [show i + (tLen G u₁ y₁ - i) = tLen G u₁ y₁ by omega,
    show j + (tLen G u₁ y₁ - i) = tLen G u₂ y₂ by omega] at h
  simp only [otherDart, otherEnd, otherPrev, h]

/-- Any internal vertex `w ∈ V2 G` determines its containing thread uniquely (up to reversal). -/
theorem dart_eq_or_otherDart_of_mem_internals {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u₁ y₁ u₂ y₂ w : V} (hu₁ : 3 ≤ G.degree u₁) (huy₁ : G.Adj u₁ y₁)
    (hu₂ : 3 ≤ G.degree u₂) (huy₂ : G.Adj u₂ y₂)
    (hw₁ : w ∈ threadInternals G u₁ y₁) (hw₂ : w ∈ threadInternals G u₂ y₂) :
    (u₂, y₂) = (u₁, y₁) ∨ (u₂, y₂) = otherDart G u₁ y₁ := by
  simp only [threadInternals, List.mem_map, List.mem_range] at hw₁ hw₂
  obtain ⟨i, hi, hwi⟩ := hw₁
  obtain ⟨j, hj, hwj⟩ := hw₂
  have hdegw : G.degree w = 2 := by rw [← hwi]; exact (tLen_spec G hδ hu₁ huy₁).2 i hi
  have hadj1 : G.Adj (threadPair G u₁ y₁ i).1 w := by rw [← hwi]; exact threadPair_adj G huy₁ i
  have hadj2 : G.Adj (threadPair G u₂ y₂ j).1 w := by rw [← hwj]; exact threadPair_adj G huy₂ j
  obtain ⟨_, _, _, hnb⟩ := stepDeg2_of_deg2 G hadj1 hdegw
  have hmem : (threadPair G u₂ y₂ j).1 ∈ G.neighborFinset w :=
    (G.mem_neighborFinset _ _).mpr hadj2.symm
  rw [hnb] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hsame | hrev_nb
  · left
    have hpeq : threadPair G u₁ y₁ i = threadPair G u₂ y₂ j :=
      Prod.ext hsame.symm (hwi.trans hwj.symm)
    have ho := otherDart_eq_of_threadPair_eq G hδ hu₁ huy₁ hu₂ huy₂ hi hj hpeq
    have h1 := otherDart_otherDart G hδ hu₁ huy₁
    have h2 := otherDart_otherDart G hδ hu₂ huy₂
    have h1' : otherEnd G u₁ y₁ = otherEnd G u₂ y₂ := congrArg Prod.fst ho
    have h2' : otherPrev G u₁ y₁ = otherPrev G u₂ y₂ := congrArg Prod.snd ho
    rw [← h2, ← h1', ← h2', h1]
  · right
    have hEnd1 := (tLen_spec G hδ hu₁ huy₁).1
    have hAdj1 := otherDart_adj G huy₁
    have ht1 := tLen_otherDart G hδ hu₁ huy₁
    set k := tLen G u₁ y₁ - 1 - i
    have hk : k < tLen G (otherEnd G u₁ y₁) (otherPrev G u₁ y₁) := by omega
    have hpair_rev : threadPair G (otherEnd G u₁ y₁) (otherPrev G u₁ y₁) k =
        ((stepDeg2 G ((threadPair G u₁ y₁ i).1, w)).2, w) := by
      rw [threadPair_otherDart G hδ hu₁ huy₁ k (by omega)]
      have hidx : tLen G u₁ y₁ - k = i + 1 := by omega
      rw [hidx, threadPair_succ]
      have hstep : threadPair G u₁ y₁ i = ((threadPair G u₁ y₁ i).1, w) := Prod.ext rfl hwi
      rw [hstep]
      exact Prod.ext rfl (stepDeg2_of_deg2 G hadj1 hdegw).1
    have hpeq : threadPair G (otherEnd G u₁ y₁) (otherPrev G u₁ y₁) k = threadPair G u₂ y₂ j := by
      rw [hpair_rev]
      exact Prod.ext hrev_nb.symm hwj.symm
    have ho := otherDart_eq_of_threadPair_eq G hδ hEnd1 hAdj1 hu₂ huy₂ hk hj hpeq
    rw [otherDart_otherDart G hδ hu₁ huy₁] at ho
    have h2 := otherDart_otherDart G hδ hu₂ huy₂
    have h1' : u₁ = otherEnd G u₂ y₂ := congrArg Prod.fst ho
    have h2' : y₁ = otherPrev G u₂ y₂ := congrArg Prod.snd ho
    rw [← h2, ← h1', ← h2']

/-- In a connected finite graph with `δ ≥ 2` and nonempty `V3 G`, every vertex `w ∈ V2 G` lies
inside the maximal thread of some dart `(u, y)` with `u ∈ V3 G`. -/
theorem exists_dart_of_mem_V2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hδ : ∀ v, 2 ≤ G.degree v) (hV3 : (V3 G).Nonempty)
    {w : V} (hw : w ∈ V2 G) :
    ∃ u ∈ V3 G, ∃ y, G.Adj u y ∧ w ∈ threadInternals G u y := by
  classical
  obtain ⟨u, huV3, humin⟩ := Finset.exists_min_image (V3 G) (fun x => G.dist x w) hV3
  obtain ⟨p₀, hp₀len⟩ := hconn.exists_walk_length_eq_dist u w
  let p := p₀.bypass
  have hp_path : p.IsPath := p₀.bypass_isPath
  have hplen : p.length = G.dist u w := le_antisymm (p₀.length_bypass_le_length.trans hp₀len.le)
    (SimpleGraph.dist_le p)
  have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp huV3
  have hw2 : G.degree w = 2 := (mem_V2 G).mp hw
  have hne_uw : u ≠ w := fun h => by rw [h] at hu3; omega
  have hpos : 1 ≤ p.length := by
    cases hp : p with
    | nil => exact absurd rfl hne_uw
    | cons _ _ => simp
  have hint_deg2 : ∀ i, 1 ≤ i → i ≤ p.length → G.degree (p.getVert i) = 2 := by
    intro i hi1 hile
    have hlt3 : G.degree (p.getVert i) < 3 := by
      by_contra hge
      push Not at hge
      have hmem : p.getVert i ∈ V3 G := (mem_V3 G).mpr hge
      have hsup : p.getVert i ∈ p.support := p.getVert_mem_support i
      have hlen_sum :
          (p.takeUntil (p.getVert i) hsup).length + (p.dropUntil (p.getVert i) hsup).length =
            p.length := by
        rw [← Walk.length_append, p.take_spec hsup]
      have hne_u : p.getVert i ≠ u := by
        intro heq
        have hnodup := hp_path.support_nodup
        have hi_lt : i < p.support.length := by rw [Walk.length_support]; omega
        have h0_lt : 0 < p.support.length := by rw [Walk.length_support]; omega
        have h1 : p.support[i]'hi_lt = p.getVert i := Walk.support_getElem_eq_getVert p hi_lt
        have h2 : p.support[0]'h0_lt = u := by
          rw [Walk.support_getElem_eq_getVert p h0_lt, Walk.getVert_zero]
        have hidx : (⟨i, hi_lt⟩ : Fin p.support.length) = ⟨0, h0_lt⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) (h1.trans (heq.trans h2.symm))
        have hval : i = 0 := congrArg Fin.val hidx
        omega
      have htake_pos : 1 ≤ (p.takeUntil (p.getVert i) hsup).length := by
        by_contra hlt1
        have h0 : (p.takeUntil (p.getVert i) hsup).length = 0 := by omega
        exact hne_u (Walk.eq_of_length_eq_zero h0).symm
      have hdist_le : G.dist (p.getVert i) w ≤ (p.dropUntil (p.getVert i) hsup).length :=
        SimpleGraph.dist_le _
      have hmin := humin (p.getVert i) hmem
      omega
    have := hδ (p.getVert i)
    omega
  let y := p.getVert 1
  have huy : G.Adj u y := by
    have := p.adj_getVert_succ (i := 0) (by omega)
    simpa [y] using this
  have hfollow : ∀ i < p.length,
      threadPair G u y i = (p.getVert i, p.getVert (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [threadPair_zero, y]
    | succ i ih =>
      intro hi
      rw [threadPair_succ, ih (by omega)]
      have hadj1 : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
      have hadj2 : G.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := p.adj_getVert_succ hi
      have hdeg2 : G.degree (p.getVert (i + 1)) = 2 := hint_deg2 (i + 1) (by omega) (by omega)
      have hne : p.getVert (i + 2) ≠ p.getVert i := by
        intro heq
        have hnodup := hp_path.support_nodup
        have hi2_lt : i + 2 < p.support.length := by rw [Walk.length_support]; omega
        have hi0_lt : i < p.support.length := by rw [Walk.length_support]; omega
        have h1 : p.support[i + 2]'hi2_lt = p.getVert (i + 2) :=
          Walk.support_getElem_eq_getVert p hi2_lt
        have h2 : p.support[i]'hi0_lt = p.getVert i :=
          Walk.support_getElem_eq_getVert p hi0_lt
        have hidx : (⟨i + 2, hi2_lt⟩ : Fin p.support.length) = ⟨i, hi0_lt⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) (h1.trans (heq.trans h2.symm))
        have hval : i + 2 = i := congrArg Fin.val hidx
        omega
      exact stepDeg2_eq_of_adj_ne G hadj1 hdeg2 hadj2 hne
  have hplen_le : p.length ≤ tLen G u y := by
    by_contra hlt
    have h3 := (tLen_spec G hδ hu3 huy).1
    rw [otherEnd, hfollow (tLen G u y) (by omega)] at h3
    change 3 ≤ G.degree (p.getVert (tLen G u y + 1)) at h3
    have h2 := hint_deg2 (tLen G u y + 1) (by omega) (by omega)
    omega
  refine ⟨u, huV3, y, huy, ?_⟩
  simp only [threadInternals, List.mem_map, List.mem_range]
  refine ⟨p.length - 1, by omega, ?_⟩
  rw [hfollow (p.length - 1) (by omega)]
  have hlast : p.length - 1 + 1 = p.length := by omega
  change p.getVert (p.length - 1 + 1) = w
  rw [hlast, Walk.getVert_length]

/-- Exact thread-length counting identity: summing `tLen G u y` over all darts `(u, y)` leaving
`V3 G` counts each vertex of `V2 G` exactly twice. -/
theorem two_mul_card_V2_eq_sum_tLen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hδ : ∀ v, 2 ≤ G.degree v) (hV3 : (V3 G).Nonempty) :
    2 * (V2 G).card = ∑ u ∈ V3 G, ∑ y ∈ G.neighborFinset u, tLen G u y := by
  classical
  let D : Finset (V × V) := (V3 G).biUnion (fun u => (G.neighborFinset u).image (fun y => (u, y)))
  have hmem_D : ∀ d : V × V, d ∈ D ↔ d.1 ∈ V3 G ∧ G.Adj d.1 d.2 := by
    intro ⟨u, y⟩
    simp only [D, Finset.mem_biUnion, Finset.mem_image, G.mem_neighborFinset]
    constructor
    · rintro ⟨u', hu', y', hy', hEq⟩
      have h1 : u' = u := congrArg Prod.fst hEq
      have h2 : y' = y := congrArg Prod.snd hEq
      subst h1; subst h2
      exact ⟨hu', hy'⟩
    · rintro ⟨hu, huy⟩
      exact ⟨u, hu, y, huy, rfl⟩
  have hLHS : ∑ u ∈ V3 G, ∑ y ∈ G.neighborFinset u, tLen G u y =
      ∑ d ∈ D, (threadInternals G d.1 d.2).toFinset.card := by
    have hsum_D : ∑ d ∈ D, tLen G d.1 d.2 = ∑ u ∈ V3 G, ∑ y ∈ G.neighborFinset u, tLen G u y := by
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
    rw [← hsum_D]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hu, huy⟩ := (hmem_D d).mp hd
    rw [List.toFinset_card_of_nodup (threadInternals_nodup G hδ ((mem_V3 G).mp hu) huy)]
    simp [threadInternals]
  rw [hLHS]
  have hdouble :
      ∑ d ∈ D, (threadInternals G d.1 d.2).toFinset.card =
        ∑ w ∈ V2 G, (D.filter (fun d => w ∈ threadInternals G d.1 d.2)).card := by
    calc ∑ d ∈ D, (threadInternals G d.1 d.2).toFinset.card
        = ∑ d ∈ D, ∑ w ∈ V2 G, if w ∈ threadInternals G d.1 d.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          obtain ⟨hu, huy⟩ := (hmem_D d).mp hd
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext w
          simp only [Finset.mem_filter, List.mem_toFinset]
          constructor
          · intro hw
            simp only [threadInternals, List.mem_map, List.mem_range] at hw
            obtain ⟨i, hi, rfl⟩ := hw
            exact ⟨(mem_V2 G).mpr ((tLen_spec G hδ ((mem_V3 G).mp hu) huy).2 i hi),
              by simp only [threadInternals, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩⟩
          · exact And.right
      _ = ∑ w ∈ V2 G, ∑ d ∈ D, if w ∈ threadInternals G d.1 d.2 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ w ∈ V2 G, (D.filter (fun d => w ∈ threadInternals G d.1 d.2)).card := by
          refine Finset.sum_congr rfl fun w _ => by rw [Finset.sum_boole, Nat.cast_id]
  rw [hdouble]
  have hfiber : ∀ w ∈ V2 G, (D.filter (fun d => w ∈ threadInternals G d.1 d.2)).card = 2 := by
    intro w hw
    obtain ⟨u, hu, y, huy, hwu⟩ := exists_dart_of_mem_V2 G hconn hδ hV3 hw
    have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp hu
    have hset : D.filter (fun d => w ∈ threadInternals G d.1 d.2) = {(u, y), otherDart G u y} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hwd⟩
        obtain ⟨hd1, hd2⟩ := (hmem_D d).mp hd
        exact dart_eq_or_otherDart_of_mem_internals G hδ hu3 huy ((mem_V3 G).mp hd1) hd2 hwu hwd
      · rintro (rfl | rfl)
        · exact ⟨(hmem_D _).mpr ⟨hu, huy⟩, hwu⟩
        · exact ⟨(hmem_D _).mpr ⟨(mem_V3 G).mpr (tLen_spec G hδ hu3 huy).1,
            otherDart_adj G huy⟩, (mem_threadInternals_otherDart G hδ hu3 huy).mpr hwu⟩
    rw [hset, Finset.card_pair (otherDart_ne_self G hδ hu3 huy).symm]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Part 3: General thread-extension lemma (`extend_from_X`) -/

/-- Vertices deleted when removing a subset `X ⊆ V3 G` together with all internal degree-`2`
vertices of maximal threads incident to `X`. -/
noncomputable def delSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V := by
  classical
  exact X ∪ X.biUnion (fun u => (G.neighborFinset u).biUnion
    (fun y => (threadInternals G u y).toFinset))

lemma mem_delSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) {v : V} :
    v ∈ delSet G X ↔
      v ∈ X ∨ ∃ u ∈ X, ∃ y, G.Adj u y ∧ v ∈ threadInternals G u y := by
  classical
  simp [delSet, G.mem_neighborFinset]

/-- General thread-extension lemma: given a subset `X ⊆ V3 G`, a `C_{2k+1}`-homomorphism `f` on
`G \ delSet G X`, and an extension `c : V → Fin (2 * k + 1)` agreeing with `f` outside `delSet G X`
such that every thread leaving `X` satisfies `WalkOfLen k (tLen G u y + 1) (c u) (c (otherEnd G u y))`,
there exists a full homomorphism `G →g cycleGraph (2 * k + 1)`. -/
theorem extend_from_X {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v, 2 ≤ G.degree v)
    {k : ℕ} (X : Finset V) (hX : X ⊆ V3 G)
    (f : G.induce ((Finset.univ \ delSet G X : Finset V) : Set V) →g cycleGraph (2 * k + 1))
    (c : V → Fin (2 * k + 1))
    (hc_out : ∀ (v : V) (hv : v ∈ Finset.univ \ delSet G X), c v = f ⟨v, hv⟩)
    (hc_threads : ∀ u ∈ X, ∀ y, G.Adj u y →
      WalkOfLen k (tLen G u y + 1) (c u) (c (otherEnd G u y))) :
    Nonempty (G →g cycleGraph (2 * k + 1)) := by
  classical
  let idx : V × V ≃ Fin (Fintype.card (V × V)) := Fintype.equivFin (V × V)
  have hwalk_inc : ∀ u y, u ∈ V3 G → G.Adj u y → (u ∈ X ∨ otherEnd G u y ∈ X) →
      WalkOfLen k (tLen G u y + 1) (c u) (c (otherEnd G u y)) := by
    intro u y hu huy hinc
    rcases hinc with huX | hvX
    · exact hc_threads u huX y huy
    · have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp hu
      have hw := hc_threads (otherEnd G u y) hvX (otherPrev G u y) (otherDart_adj G huy)
      have ho := otherDart_otherDart G hδ hu3 huy
      have ht := tLen_otherDart G hδ hu3 huy
      rw [ht, show otherEnd G (otherEnd G u y) (otherPrev G u y) = u from congrArg Prod.fst ho] at hw
      exact walkOfLen_symm hw
  let canon (u y : V) : V × V :=
    if idx (u, y) < idx (otherDart G u y) then (u, y) else otherDart G u y
  have hcanon_symm : ∀ u y, u ∈ V3 G → G.Adj u y →
      canon (otherEnd G u y) (otherPrev G u y) = canon u y := by
    intro u y hu huy
    have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp hu
    have ho := otherDart_otherDart G hδ hu3 huy
    have hne := otherDart_ne_self G hδ hu3 huy
    have hne_idx : idx (otherDart G u y) ≠ idx (u, y) := fun h => hne (idx.injective h)
    unfold canon
    show (if idx (otherDart G u y) < idx (otherDart G (otherEnd G u y) (otherPrev G u y))
      then otherDart G u y else otherDart G (otherEnd G u y) (otherPrev G u y)) = _
    rw [ho]
    by_cases h : idx (u, y) < idx (otherDart G u y)
    · have h' : ¬ (idx (otherDart G u y) < idx (u, y)) := not_lt.mpr (le_of_lt h)
      simp only [h, h', ↓reduceIte]
    · have h' : idx (otherDart G u y) < idx (u, y) := lt_of_le_of_ne (not_lt.mp h) hne_idx
      simp only [h, h', ↓reduceIte]
  have hmem_int_X : ∀ w ∈ delSet G X, w ∉ X →
      ∃ d : V × V, d.1 ∈ V3 G ∧ G.Adj d.1 d.2 ∧ (d.1 ∈ X ∨ otherEnd G d.1 d.2 ∈ X) ∧
        d = canon d.1 d.2 ∧ w ∈ threadInternals G d.1 d.2 := by
    intro w hw hwnX
    rcases (mem_delSet G X).mp hw with hwX | ⟨u, huX, y, huy, hwu⟩
    · exact absurd hwX hwnX
    · have huV3 : u ∈ V3 G := hX huX
      have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp huV3
      by_cases hlt : idx (u, y) < idx (otherDart G u y)
      · refine ⟨(u, y), huV3, huy, Or.inl huX, by simp [canon, hlt], hwu⟩
      · have ho := otherDart_otherDart G hδ hu3 huy
        refine ⟨otherDart G u y, (mem_V3 G).mpr (tLen_spec G hδ hu3 huy).1, otherDart_adj G huy,
          Or.inr (by
            change otherEnd G (otherEnd G u y) (otherPrev G u y) ∈ X
            rw [show otherEnd G (otherEnd G u y) (otherPrev G u y) = u from congrArg Prod.fst ho]
            exact huX), ?_,
          (mem_threadInternals_otherDart G hδ hu3 huy).mpr hwu⟩
        show otherDart G u y = canon (otherEnd G u y) (otherPrev G u y)
        rw [hcanon_symm u y huV3 huy]
        simp [canon, hlt]
  let colOfDart (u y : V) (h : u ∈ V3 G ∧ G.Adj u y ∧ (u ∈ X ∨ otherEnd G u y ∈ X)) (i : ℕ) :
      Fin (2 * k + 1) :=
    (Classical.choose (hwalk_inc u y h.1 h.2.1 h.2.2)).getVert i
  let g : V → Fin (2 * k + 1) := fun v =>
    if hv : v ∈ delSet G X ∧ v ∉ X then
      let d := Classical.choose (hmem_int_X v hv.1 hv.2)
      let hd := Classical.choose_spec (hmem_int_X v hv.1 hv.2)
      let hi := (List.mem_map.mp hd.2.2.2.2).choose
      colOfDart d.1 d.2 ⟨hd.1, hd.2.1, hd.2.2.1⟩ (hi + 1)
    else c v
  have hg_V3 : ∀ z, 3 ≤ G.degree z → g z = c z := by
    intro z hz3
    have hnot : ¬ (z ∈ delSet G X ∧ z ∉ X) := by
      rintro ⟨hzD, hznX⟩
      rcases (mem_delSet G X).mp hzD with hzX | ⟨u', hu'X, y', hu'y', hzw⟩
      · exact hznX hzX
      · simp only [threadInternals, List.mem_map, List.mem_range] at hzw
        obtain ⟨j, hj, rfl⟩ := hzw
        have := (tLen_spec G hδ ((mem_V3 G).mp (hX hu'X)) hu'y').2 j hj
        omega
    simp [g, hnot]
  have hg_on_dart : ∀ (u y : V) (h : u ∈ V3 G ∧ G.Adj u y ∧ (u ∈ X ∨ otherEnd G u y ∈ X)),
      canon u y = (u, y) →
      (∀ i ≤ tLen G u y, g (threadPair G u y i).1 = colOfDart u y h i) ∧
      g (otherEnd G u y) = colOfDart u y h (tLen G u y + 1) := by
    intro u y h hcan
    have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp h.1
    have hEnd3 : 3 ≤ G.degree (otherEnd G u y) := (tLen_spec G hδ hu3 h.2.1).1
    have hp_len := Classical.choose_spec (hwalk_inc u y h.1 h.2.1 h.2.2)
    have hEnd_eq : g (otherEnd G u y) = colOfDart u y h (tLen G u y + 1) := by
      rw [hg_V3 _ hEnd3]
      dsimp only [colOfDart]
      let p := Classical.choose (hwalk_inc u y h.1 h.2.1 h.2.2)
      exact p.getVert_length.symm.trans (congrArg p.getVert hp_len)
    refine ⟨fun i hi => ?_, hEnd_eq⟩
    by_cases hi0 : i = 0
    · subst hi0
      rw [threadPair_zero, hg_V3 u hu3]
      dsimp [colOfDart]
      rw [Walk.getVert_zero]
    · have hprev_lt : i - 1 < tLen G u y := by omega
      have hv_eq : (threadPair G u y i).1 = (threadPair G u y (i - 1)).2 := by
        have hidx : i - 1 + 1 = i := by omega
        conv_lhs => rw [← hidx]
        exact threadPair_fst_succ G hδ hu3 h.2.1 hprev_lt
      rw [hv_eq]
      set v := (threadPair G u y (i - 1)).2
      have hv_mem : v ∈ threadInternals G u y := by
        simp only [threadInternals, List.mem_map, List.mem_range]
        exact ⟨i - 1, hprev_lt, rfl⟩
      have hv_deg2 : G.degree v = 2 := (tLen_spec G hδ hu3 h.2.1).2 (i - 1) hprev_lt
      have hv_notX : v ∉ X := fun hvX => by
        have := (mem_V3 G).mp (hX hvX); omega
      have hv_del : v ∈ delSet G X := by
        rw [mem_delSet]
        rcases h.2.2 with huX | hvX
        · exact Or.inr ⟨u, huX, y, h.2.1, hv_mem⟩
        · exact Or.inr ⟨otherEnd G u y, hvX, otherPrev G u y, otherDart_adj G h.2.1,
            (mem_threadInternals_otherDart G hδ hu3 h.2.1).mpr hv_mem⟩
      have hv_cond : v ∈ delSet G X ∧ v ∉ X := ⟨hv_del, hv_notX⟩
      simp only [g, hv_cond]
      set d := Classical.choose (hmem_int_X v hv_del hv_notX)
      have hd := Classical.choose_spec (hmem_int_X v hv_del hv_notX)
      have hd_eq : d = (u, y) := by
        have hor := dart_eq_or_otherDart_of_mem_internals G hδ hu3 h.2.1
          ((mem_V3 G).mp hd.1) hd.2.1 hv_mem hd.2.2.2.2
        rcases hor with heq | heq
        · exact heq
        · have hc_eq : canon d.1 d.2 = canon u y := by
            rw [show d.1 = otherEnd G u y from congrArg Prod.fst heq,
              show d.2 = otherPrev G u y from congrArg Prod.snd heq]
            exact hcanon_symm u y h.1 h.2.1
          exact hd.2.2.2.1.trans (hc_eq.trans hcan)
      have hd1 : d.1 = u := congrArg Prod.fst hd_eq
      have hd2 : d.2 = y := congrArg Prod.snd hd_eq
      set j := (List.mem_map.mp hd.2.2.2.2).choose
      have hj_spec := (List.mem_map.mp hd.2.2.2.2).choose_spec
      have hj_lt : j < tLen G u y := by
        have hmem_r : j ∈ List.range (tLen G d.1 d.2) := hj_spec.1
        rw [List.mem_range, hd1, hd2] at hmem_r
        exact hmem_r
      have hj_eq : j = i - 1 := by
        have hnodup := threadInternals_nodup G hδ hu3 h.2.1
        rw [threadInternals, List.nodup_map_iff_inj_on List.nodup_range] at hnodup
        apply hnodup j (List.mem_range.mpr hj_lt) (i - 1) (List.mem_range.mpr hprev_lt)
        have hval : (threadPair G d.1 d.2 j).2 = v := hj_spec.2
        rw [hd1, hd2] at hval
        exact hval
      have hidx_eq : j + 1 = i := by omega
      have hcol_eq : ∀ (u' y' : V) (h' : u' ∈ V3 G ∧ G.Adj u' y' ∧ (u' ∈ X ∨ otherEnd G u' y' ∈ X))
          (n' : ℕ), u' = u → y' = y → n' = i → colOfDart u' y' h' n' = colOfDart u y h i := by
        rintro _ _ h' _ rfl rfl rfl; rfl
      exact hcol_eq d.1 d.2 ⟨hd.1, hd.2.1, hd.2.2.1⟩ (j + 1) hd1 hd2 hidx_eq
  -- Single helper for any edge whose first endpoint lies in delSet G X
  have hg_adj_of_mem_delSet : ∀ {a b : V}, G.Adj a b → a ∈ delSet G X →
      (cycleGraph (2 * k + 1)).Adj (g a) (g b) := by
    intro a b hab ha
    by_cases haV3 : 3 ≤ G.degree a
    · have haX : a ∈ X := by
        rcases (mem_delSet G X).mp ha with h | ⟨u', hu'X, y', hu'y', haw⟩
        · exact h
        · simp only [threadInternals, List.mem_map, List.mem_range] at haw
          obtain ⟨j, hj, rfl⟩ := haw
          have := (tLen_spec G hδ ((mem_V3 G).mp (hX hu'X)) hu'y').2 j hj; omega
      have haV3' : a ∈ V3 G := (mem_V3 G).mpr haV3
      by_cases hlt : idx (a, b) < idx (otherDart G a b)
      · have hinc : a ∈ V3 G ∧ G.Adj a b ∧ (a ∈ X ∨ otherEnd G a b ∈ X) :=
          ⟨haV3', hab, Or.inl haX⟩
        have hcan : canon a b = (a, b) := by simp [canon, hlt]
        obtain ⟨hwalk_g, hwalk_end⟩ := hg_on_dart a b hinc hcan
        have hp_len := Classical.choose_spec (hwalk_inc a b hinc.1 hinc.2.1 hinc.2.2)
        have hga : g a = colOfDart a b hinc 0 := by
          have := hwalk_g 0 (Nat.zero_le _)
          rwa [threadPair_zero] at this
        have hgb : g b = colOfDart a b hinc 1 := by
          by_cases ht0 : tLen G a b = 0
          · have hb_end : otherEnd G a b = b := by rw [otherEnd, ht0, threadPair_zero]
            calc g b = g (otherEnd G a b) := congrArg g hb_end.symm
              _ = colOfDart a b hinc (tLen G a b + 1) := hwalk_end
              _ = colOfDart a b hinc 1 := by rw [ht0]
          · have := hwalk_g 1 (by omega)
            rw [threadPair_fst_succ G hδ haV3 hab (by omega), threadPair_zero] at this
            exact this
        rw [hga, hgb]
        exact (Classical.choose (hwalk_inc a b hinc.1 hinc.2.1 hinc.2.2)).adj_getVert_succ
          (by omega)
      · let u := otherEnd G a b
        let y := otherPrev G a b
        have ho := otherDart_otherDart G hδ haV3 hab
        have hrev_end : otherEnd G u y = a := congrArg Prod.fst ho
        have hrev_prev : otherPrev G u y = b := congrArg Prod.snd ho
        have hu3 : 3 ≤ G.degree u := (tLen_spec G hδ haV3 hab).1
        have huy : G.Adj u y := otherDart_adj G hab
        have hinc : u ∈ V3 G ∧ G.Adj u y ∧ (u ∈ X ∨ otherEnd G u y ∈ X) :=
          ⟨(mem_V3 G).mpr hu3, huy, Or.inr (hrev_end.symm ▸ haX)⟩
        have hcan : canon u y = (u, y) := by
          show canon (otherEnd G a b) (otherPrev G a b) = (otherEnd G a b, otherPrev G a b)
          rw [hcanon_symm a b haV3' hab]
          simp only [canon, hlt, ↓reduceIte]
          rfl
        obtain ⟨hwalk_g, hwalk_end⟩ := hg_on_dart u y hinc hcan
        have hp_len := Classical.choose_spec (hwalk_inc u y hinc.1 hinc.2.1 hinc.2.2)
        have hga : g a = colOfDart u y hinc (tLen G u y + 1) := by
          rw [← hrev_end, hwalk_end]
        have hgb : g b = colOfDart u y hinc (tLen G u y) := by
          rw [← hrev_prev]; exact hwalk_g (tLen G u y) le_rfl
        rw [hga, hgb]
        exact ((Classical.choose (hwalk_inc u y hinc.1 hinc.2.1 hinc.2.2)).adj_getVert_succ
          (by omega)).symm
    · have ha2 : G.degree a = 2 := by have := hδ a; omega
      have ha_notX : a ∉ X := fun h => by have := (mem_V3 G).mp (hX h); omega
      obtain ⟨d, hd1, hd2, hdX, hdcan, had⟩ := hmem_int_X a ha ha_notX
      have hd_inc : d.1 ∈ V3 G ∧ G.Adj d.1 d.2 ∧ (d.1 ∈ X ∨ otherEnd G d.1 d.2 ∈ X) :=
        ⟨hd1, hd2, hdX⟩
      obtain ⟨hwalk_g, hwalk_end⟩ := hg_on_dart d.1 d.2 hd_inc hdcan.symm
      have hp_len := Classical.choose_spec (hwalk_inc d.1 d.2 hd_inc.1 hd_inc.2.1 hd_inc.2.2)
      simp only [threadInternals, List.mem_map, List.mem_range] at had
      obtain ⟨i, hi, hai⟩ := had
      have hdu3 : 3 ≤ G.degree d.1 := (mem_V3 G).mp hd1
      have hadj_prev : G.Adj (threadPair G d.1 d.2 i).1 a := by
        rw [← hai]; exact threadPair_adj G hd2 i
      obtain ⟨_, _, _, hnb⟩ := stepDeg2_of_deg2 G hadj_prev ha2
      have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr hab
      rw [hnb] at hb_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
      have hga : g a = colOfDart d.1 d.2 hd_inc (i + 1) := by
        have := hwalk_g (i + 1) (by omega)
        rwa [threadPair_fst_succ G hδ hdu3 hd2 hi, hai] at this
      rcases hb_mem with rfl | hb_next
      · have hgb : g (threadPair G d.1 d.2 i).1 = colOfDart d.1 d.2 hd_inc i :=
          hwalk_g i (by omega)
        rw [hga, hgb]
        exact ((Classical.choose (hwalk_inc d.1 d.2 hd_inc.1 hd_inc.2.1 hd_inc.2.2)).adj_getVert_succ
          (by omega)).symm
      · have hb_eq : b = (threadPair G d.1 d.2 (i + 1)).2 := by
          rw [hb_next, threadPair_succ, show threadPair G d.1 d.2 i =
            ((threadPair G d.1 d.2 i).1, a) from Prod.ext rfl hai]
        rw [hb_eq]
        have hgb : g (threadPair G d.1 d.2 (i + 1)).2 = colOfDart d.1 d.2 hd_inc (i + 2) := by
          by_cases hlast : i + 1 = tLen G d.1 d.2
          · rw [show (threadPair G d.1 d.2 (i + 1)).2 = otherEnd G d.1 d.2 by
              rw [otherEnd, hlast], hwalk_end, ← hlast]
          · have := hwalk_g (i + 2) (by omega)
            rwa [threadPair_fst_succ G hδ hdu3 hd2 (by omega)] at this
        rw [hga, hgb]
        exact (Classical.choose (hwalk_inc d.1 d.2 hd_inc.1 hd_inc.2.1 hd_inc.2.2)).adj_getVert_succ
          (by omega)
  refine ⟨⟨g, fun {a b} hab => ?_⟩⟩
  by_cases ha : a ∈ delSet G X
  · exact hg_adj_of_mem_delSet hab ha
  · by_cases hb : b ∈ delSet G X
    · exact (hg_adj_of_mem_delSet hab.symm hb).symm
    · have ha_out : a ∈ Finset.univ \ delSet G X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
      have hb_out : b ∈ Finset.univ \ delSet G X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
      have hga : g a = f ⟨a, ha_out⟩ := by
        have hnot : ¬ (a ∈ delSet G X ∧ a ∉ X) := fun h => ha h.1
        simp only [g, hnot, ↓reduceDIte]
        exact hc_out a ha_out
      have hgb : g b = f ⟨b, hb_out⟩ := by
        have hnot : ¬ (b ∈ delSet G X ∧ b ∉ X) := fun h => hb h.1
        simp only [g, hnot, ↓reduceDIte]
        exact hc_out b hb_out
      rw [hga, hgb]
      exact f.map_rel (SimpleGraph.induce_adj.mpr hab)

end PentagonThreeCycle
