module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

/-!
# Brooks' Theorem for Cubic Graphs of Girth at Least 4

We give a self-contained Lean 4 / Mathlib proof that every finite cubic graph of girth at least $4$
admits a homomorphism to `cycleGraph 3` (equivalently, is $3$-colourable).

## Proof overview

1. Since `cycleGraph 3 = ⊤`, a homomorphism `G →g cycleGraph 3` is a proper $3$-colouring of `G`.
2. Girth at least $4$ rules out triangles (`no_triangle_of_four_le_egirth`).
3. Colouring `G` reduces to colouring each connected component `C.toSimpleGraph`, which inherits
   $3$-regularity and triangle-freeness.
4. **Greedy extension (`greedy_extend`):** Given a connected induced subgraph on a finite set `U`
   containing a root `r` in a graph of maximum degree at most $3$, any proper $3$-colouring of
   `Uᶜ` extends to a proper $3$-colouring of all vertices except `r` by iteratively colouring and
   removing a vertex of maximum distance from `r` in `U`.
5. This yields $3$-colourability whenever a connected graph with $\Delta \le 3$ either has a
   vertex of degree at most $2$ (`colorable_of_exists_deg_le_two`) or admits a Lovász triple
   `(r, x, y)` with `r ~ x`, `r ~ y`, `x ≠ y`, `¬ x ~ y`, and `H \ {x, y}` connected
   (`colorable_of_lovasz_triple`).
6. For a connected cubic triangle-free graph `H` (`colorable_connected_cubic_triangle_free`):
   - If `H` has a cut vertex `w`, each component of `H \ {w}` together with `w` gives a connected
     subgraph where `w` has degree at most $2$; translating each $3$-colouring so `w` gets colour
     `0` glues them into a proper $3$-colouring of `H`.
   - Otherwise `H` is $2$-connected. Fix `u` and set `S' = V \ {u}`. If `H[S']` has no cut vertex,
     pick a neighbour `v₀` of `u` and another neighbour `z ≠ u` of `v₀` to get a Lovász triple
     `(v₀, u, z)`. If `H[S']` has a cut vertex, take minimal separating pieces `(c₁, C₁)` and
     `(c₂, C₂)` with `C₂ ⊆ S' \ (C₁ ∪ {c₁})`; then no vertex in `C₁ ∪ C₂` disconnects `H[S']`,
     `u` has neighbours `x ∈ C₁` and `y ∈ C₂`, and `H \ {x, y}` is connected, yielding a Lovász
     triple `(u, x, y)`.
-/

@[expose] public section

open SimpleGraph

namespace PentagonThreeCycle

/-- If `A` is closed under adjacency inside `T`, then membership in `A` is invariant along any
walk whose support stays in `T`. -/
lemma walk_stays {W : Type*} {H : SimpleGraph W} {A T : Set W}
    (hclosed : ∀ x ∈ T, ∀ y ∈ T, H.Adj x y → (x ∈ A ↔ y ∈ A))
    {u v : W} (p : H.Walk u v) (hp : ∀ z ∈ p.support, z ∈ T) :
    u ∈ A ↔ v ∈ A := by
  induction p with
  | nil => rfl
  | @cons a b _ hab q ih =>
    exact (hclosed a (hp a (by simp)) b (hp b (by simp)) hab).trans
      (ih fun z hz => hp z (by simp [hz]))

/-- If a walk `p : H.Walk u c` stays in `S` and visits `c` only once (at its endpoint), and `C`
has no edges to `(S.erase c) \ C`, then every vertex `z ≠ c` on `p` agrees with `u` on membership
in `C`. -/
lemma walk_takeUntil_stays {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {S C : Finset W} {c : W}
    (hclosed : ∀ x ∈ S.erase c, ∀ y ∈ S.erase c, H.Adj x y → (x ∈ C ↔ y ∈ C))
    {u : W} (p : H.Walk u c) (hp : ∀ z ∈ p.support, z ∈ S)
    (hc1 : p.support.count c = 1) :
    ∀ z ∈ p.support, z ≠ c → (u ∈ C ↔ z ∈ C) := by
  intro z hz hzc
  have hsub : ∀ w ∈ (p.takeUntil z hz).support, w ∈ S.erase c := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_, hp w (p.support_takeUntil_subset_support hz hw)⟩
    intro hwc
    subst hwc
    have hspec := congrArg (fun q => q.support.count w) (p.take_spec hz)
    have h1 : 1 ≤ (p.takeUntil z hz).support.count w := List.count_pos_iff.mpr hw
    have htail : 1 ≤ (p.dropUntil z hz).support.tail.count w := by
      generalize hq : p.dropUntil z hz = d
      cases d with
      | nil => exact absurd rfl hzc
      | cons _ r =>
        simp only [Walk.support_cons, List.tail_cons]
        exact List.count_pos_iff.mpr (Walk.end_mem_support r)
    rw [Walk.support_append, List.count_append] at hspec
    omega
  exact walk_stays hclosed (p.takeUntil z hz) hsub

/-- Every non-trivial walk starts with an edge to a vertex in its support. -/
lemma walk_first_adj {W : Type*} {H : SimpleGraph W} {a b : W} (p : H.Walk a b)
    (hab : a ≠ b) : ∃ x ∈ p.support, H.Adj a x := by
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact ⟨_, by simp, hadj⟩

/-- Any walk starting inside `A` and ending outside `A` crosses an edge from `A` to `Aᶜ`. -/
lemma walk_exits {W : Type*} {H : SimpleGraph W} {A : Set W} {a b : W} (p : H.Walk a b)
    (ha : a ∈ A) (hb : b ∉ A) :
    ∃ x ∈ p.support, ∃ y ∈ p.support, x ∈ A ∧ y ∉ A ∧ H.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons v₁ v₂ _ hadj q ih =>
    by_cases hv₂ : v₂ ∈ A
    · obtain ⟨x, hx, y, hy, hxA, hyA, hxy⟩ := ih hv₂ hb
      exact ⟨x, by simp [hx], y, by simp [hy], hxA, hyA, hxy⟩
    · exact ⟨v₁, by simp, v₂, by simp, ha, hv₂, hadj⟩

/-- Any subset of `Fin 3` of cardinality at most `2` omits some colour. -/
lemma exists_color_avoiding (s : Finset (Fin 3)) (hs : s.card ≤ 2) :
    ∃ col : Fin 3, col ∉ s := by
  by_contra h
  push Not at h
  have hcard : 3 ≤ s.card := by simpa using Finset.card_le_card (fun x _ => h x : Finset.univ ⊆ s)
  omega

/-- Vertices in the support of a projected induced walk lift back to its support. -/
lemma walk_induce_map_mem {W : Type*} {H : SimpleGraph W} {S : Set W}
    {x y : S} (q : (H.induce S).Walk x y) {z : W}
    (hz : z ∈ (q.map (Embedding.induce S).toHom).support) :
    ∃ u ∈ q.support, u.1 = z := by
  induction q with
  | @nil u =>
    simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨u, by simp, hz.symm⟩
  | @cons u v _ _ q' ih =>
    simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := ih hz'
      exact ⟨t, by simp [ht], rfl⟩

/-- Reachability in an induced subgraph `H.induce S` is equivalent to the existence of a walk in
`H` whose support lies inside `S`. -/
lemma reachable_induce_iff {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (ha : a ∈ S) (hb : b ∈ S) :
    (H.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ ↔
      ∃ p : H.Walk a b, ∀ z ∈ p.support, z ∈ S := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.map (Embedding.induce S).toHom, fun z hz => ?_⟩
    obtain ⟨u, _, rfl⟩ := walk_induce_map_mem p hz
    exact u.2
  · rintro ⟨p, hp⟩
    exact ⟨p.induce S hp⟩

/-- Greedy extension lemma: in a finite graph with maximum degree at most `3`, given a connected
induced subgraph on `U` containing `r` and a proper `3`-colouring `c₀` outside `U`, we can extend
`c₀` to a proper `3`-colouring of all vertices other than `r`. -/
lemma greedy_extend {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ 3)
    (U : Finset W) (r : W) (hr : r ∈ U)
    (hU : (H.induce (U : Set W)).Connected)
    (c₀ : W → Fin 3)
    (hc₀ : ∀ u ∉ U, ∀ v ∉ U, H.Adj u v → c₀ u ≠ c₀ v) :
    ∃ c : W → Fin 3, (∀ v ∉ U, c v = c₀ v) ∧
      (∀ u ≠ r, ∀ v ≠ r, H.Adj u v → c u ≠ c v) := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U c₀ with
  | ind n ih =>
    by_cases hsing : U = {r}
    · refine ⟨c₀, fun _ _ => rfl, fun u hu v hv hadj => ?_⟩
      exact hc₀ u (by simp [hsing, hu]) v (by simp [hsing, hv]) hadj
    · have hne : (Finset.univ : Finset (U : Set W)).Nonempty := ⟨⟨r, hr⟩, Finset.mem_univ _⟩
      obtain ⟨w, _, hwmax⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (U : Set W))
          (fun x => (H.induce (U : Set W)).dist ⟨r, hr⟩ x) hne
      have hwr : w.1 ≠ r := by
        intro heq
        have hother : ∃ x ∈ U, x ≠ r := by
          by_contra h
          push Not at h
          exact hsing (Finset.ext fun x => ⟨fun hx => by simp [h x hx], fun hx => by
            simp only [Finset.mem_singleton] at hx; exact hx ▸ hr⟩)
        obtain ⟨x, hxU, hxr⟩ := hother
        have hdist_pos : 0 < (H.induce (U : Set W)).dist ⟨r, hr⟩ ⟨x, hxU⟩ := by
          rw [Nat.pos_iff_ne_zero, SimpleGraph.dist_ne_zero_iff_ne_and_reachable]
          exact ⟨fun h => hxr (congrArg Subtype.val h).symm, hU ⟨r, hr⟩ ⟨x, hxU⟩⟩
        have hle := hwmax ⟨x, hxU⟩ (Finset.mem_univ _)
        have hweq : w = ⟨r, hr⟩ := Subtype.ext heq
        rw [hweq, SimpleGraph.dist_self] at hle
        omega
      obtain ⟨pw, _⟩ := hU.exists_walk_length_eq_dist ⟨r, hr⟩ w
      have hw_nb_in_U : ∃ w' ∈ U, w' ≠ w.1 ∧ H.Adj w.1 w' := by
        have hwne : w ≠ ⟨r, hr⟩ := fun h => hwr (congrArg Subtype.val h)
        obtain ⟨b, _, hadj⟩ := walk_first_adj pw.reverse hwne
        exact ⟨b.1, b.2, (H.ne_of_adj hadj).symm, hadj⟩
      have hU' : (H.induce ((U.erase w.1 : Finset W) : Set W)).Connected := by
        have hr' : r ∈ U.erase w.1 := Finset.mem_erase.mpr ⟨hwr.symm, hr⟩
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨r, hr'⟩, fun ⟨x, hx⟩ => ?_⟩
        have hxU : x ∈ U := Finset.mem_of_mem_erase hx
        have hxw : x ≠ w.1 := (Finset.mem_erase.mp hx).1
        obtain ⟨px, hpx⟩ := hU.exists_walk_length_eq_dist ⟨r, hr⟩ ⟨x, hxU⟩
        have hw_not_mem : w ∉ px.support := by
          intro hwmem
          have hdist_le : (H.induce (U : Set W)).dist ⟨r, hr⟩ w ≤ (px.takeUntil w hwmem).length :=
            SimpleGraph.dist_le _
          have hlen_sum :
              (px.takeUntil w hwmem).length + (px.dropUntil w hwmem).length = px.length := by
            rw [← Walk.length_append, px.take_spec hwmem]
          have hdrop_pos : 1 ≤ (px.dropUntil w hwmem).length := by
            generalize hd : px.dropUntil w hwmem = d
            cases d with
            | nil => exact absurd rfl hxw.symm
            | cons _ _ => simp
          have hmax := hwmax ⟨x, hxU⟩ (Finset.mem_univ _)
          omega
        refine (reachable_induce_iff hr' hx).mpr ⟨px.map (Embedding.induce _).toHom, fun z hz => ?_⟩
        obtain ⟨y, hy, rfl⟩ := walk_induce_map_mem px hz
        exact Finset.mem_erase.mpr ⟨fun h => hw_not_mem (Subtype.ext h ▸ hy), y.2⟩
      have hnb_out_card : ((H.neighborFinset w.1).filter (· ∉ U)).card ≤ 2 := by
        obtain ⟨w', hw'U, _, hadj⟩ := hw_nb_in_U
        have hsub : (H.neighborFinset w.1).filter (· ∉ U) ⊆ (H.neighborFinset w.1).erase w' := by
          intro z hz
          rw [Finset.mem_filter] at hz
          exact Finset.mem_erase.mpr ⟨fun h => hz.2 (h ▸ hw'U), hz.1⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((H.mem_neighborFinset w.1 w').mpr hadj),
          H.card_neighborFinset_eq_degree] at h1
        have := hdeg w.1
        omega
      obtain ⟨col, hcol⟩ := exists_color_avoiding
        (((H.neighborFinset w.1).filter (· ∉ U)).image c₀)
        (Finset.card_image_le.trans hnb_out_card)
      let c₁ : W → Fin 3 := Function.update c₀ w.1 col
      have hc₁ : ∀ u ∉ U.erase w.1, ∀ v ∉ U.erase w.1, H.Adj u v → c₁ u ≠ c₁ v := by
        intro u hu v hv hadj
        have hu' : u = w.1 ∨ u ∉ U := by
          by_cases h : u = w.1
          · exact Or.inl h
          · exact Or.inr fun hU => hu (Finset.mem_erase.mpr ⟨h, hU⟩)
        have hv' : v = w.1 ∨ v ∉ U := by
          by_cases h : v = w.1
          · exact Or.inl h
          · exact Or.inr fun hU => hv (Finset.mem_erase.mpr ⟨h, hU⟩)
        rcases hu' with rfl | huU <;> rcases hv' with rfl | hvU
        · exact absurd rfl (H.ne_of_adj hadj)
        · simp only [c₁, Function.update_self, Function.update_of_ne (H.ne_of_adj hadj).symm]
          intro heq
          exact hcol (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr hadj, hvU⟩, heq.symm⟩)
        · simp only [c₁, Function.update_self, Function.update_of_ne (H.ne_of_adj hadj)]
          intro heq
          exact hcol (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr hadj.symm, huU⟩, heq⟩)
        · have huw : u ≠ w.1 := fun h => huU (h ▸ w.2)
          have hvw : v ≠ w.1 := fun h => hvU (h ▸ w.2)
          simp only [c₁, Function.update_of_ne huw, Function.update_of_ne hvw]
          exact hc₀ u huU v hvU hadj
      obtain ⟨c, hc_out, hc_prop⟩ := ih (U.erase w.1).card
        (hcard ▸ Finset.card_erase_lt_of_mem w.2) (U.erase w.1)
        (Finset.mem_erase.mpr ⟨hwr.symm, hr⟩) hU' c₁ hc₁ rfl
      refine ⟨c, fun v hv => ?_, hc_prop⟩
      have hvw : v ≠ w.1 := fun h => hv (h ▸ w.2)
      rw [hc_out v (fun h => hv (Finset.mem_of_mem_erase h))]
      simp [c₁, hvw]

/-- Every connected finite graph with maximum degree at most `3` and at least one vertex of degree
at most `2` is `3`-colourable. -/
lemma colorable_of_exists_deg_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ v, H.degree v ≤ 3) (r : W) (hr : H.degree r ≤ 2) :
    ∃ c : W → Fin 3, ∀ u v, H.Adj u v → c u ≠ c v := by
  have hU : (H.induce ((Finset.univ : Finset W) : Set W)).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, Finset.mem_univ r⟩, fun ⟨x, hx⟩ => ?_⟩
    exact (reachable_induce_iff (Finset.mem_univ r) hx).mpr
      ⟨(hconn r x).some, fun z _ => Finset.mem_univ z⟩
  obtain ⟨c, _, hc⟩ := greedy_extend H hdeg Finset.univ r (Finset.mem_univ r) hU
    (fun _ => 0) (by simp)
  obtain ⟨col, hcol⟩ := exists_color_avoiding ((H.neighborFinset r).image c)
    (Finset.card_image_le.trans (by rwa [H.card_neighborFinset_eq_degree]))
  refine ⟨Function.update c r col, fun u v hadj => ?_⟩
  by_cases hur : u = r
  · subst hur
    simp only [Function.update_self, Function.update_of_ne (H.ne_of_adj hadj).symm]
    intro h
    exact hcol (Finset.mem_image.mpr ⟨v, (H.mem_neighborFinset u v).mpr hadj, h.symm⟩)
  · by_cases hvr : v = r
    · subst hvr
      simp only [Function.update_self, Function.update_of_ne hur]
      intro h
      exact hcol (Finset.mem_image.mpr ⟨u, (H.mem_neighborFinset v u).mpr hadj.symm, h⟩)
    · simp only [Function.update_of_ne hur, Function.update_of_ne hvr]
      exact hc u hur v hvr hadj

/-- Every finite graph with maximum degree at most `3` admitting a Lovász triple `(r, x, y)` (two
distinct non-adjacent neighbours `x, y` of `r` whose deletion leaves a connected graph) is
`3`-colourable. -/
lemma colorable_of_lovasz_triple {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ 3)
    {r x y : W} (hrx : H.Adj r x) (hry : H.Adj r y) (hxy : x ≠ y) (hnxy : ¬ H.Adj x y)
    (hU : (H.induce (((Finset.univ.erase x).erase y : Finset W) : Set W)).Connected) :
    ∃ c : W → Fin 3, ∀ u v, H.Adj u v → c u ≠ c v := by
  let U : Finset W := (Finset.univ.erase x).erase y
  have hrU : r ∈ U := by simp [U, H.ne_of_adj hrx, H.ne_of_adj hry]
  have hc₀ : ∀ u ∉ U, ∀ v ∉ U, H.Adj u v → (0 : Fin 3) ≠ 0 := by
    intro u hu v hv hadj
    have hu' : u = y ∨ u = x := by
      by_cases hy : u = y
      · exact Or.inl hy
      · by_cases hx : u = x
        · exact Or.inr hx
        · exact absurd (Finset.mem_erase.mpr ⟨hy, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ u⟩⟩) hu
    have hv' : v = y ∨ v = x := by
      by_cases hy : v = y
      · exact Or.inl hy
      · by_cases hx : v = x
        · exact Or.inr hx
        · exact absurd (Finset.mem_erase.mpr ⟨hy, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ v⟩⟩) hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact absurd rfl (H.ne_of_adj hadj)
    · exact absurd hadj.symm hnxy
    · exact absurd hadj hnxy
    · exact absurd rfl (H.ne_of_adj hadj)
  obtain ⟨c, hc_out, hc⟩ := greedy_extend H hdeg U r hrU hU (fun _ => 0) hc₀
  have hcx : c x = 0 := hc_out x (by simp [U])
  have hcy : c y = 0 := hc_out y (by simp [U])
  have himg_eq : (H.neighborFinset r).image c = ((H.neighborFinset r).erase x).image c := by
    refine Finset.Subset.antisymm (fun k hk => ?_)
      (Finset.image_subset_image (Finset.erase_subset _ _))
    rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
    by_cases hzx : z = x
    · subst hzx
      refine Finset.mem_image.mpr
        ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, (H.mem_neighborFinset r y).mpr hry⟩, ?_⟩
      rw [hcx, hcy]
    · exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, rfl⟩
  have himg_card : ((H.neighborFinset r).image c).card ≤ 2 := by
    rw [himg_eq]
    have hle := Finset.card_image_le (f := c) (s := (H.neighborFinset r).erase x)
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset r x).mpr hrx),
      H.card_neighborFinset_eq_degree] at hle
    have := hdeg r
    omega
  obtain ⟨col, hcol⟩ := exists_color_avoiding ((H.neighborFinset r).image c) himg_card
  refine ⟨Function.update c r col, fun u v hadj => ?_⟩
  by_cases hur : u = r
  · subst hur
    simp only [Function.update_self, Function.update_of_ne (H.ne_of_adj hadj).symm]
    intro h
    exact hcol (Finset.mem_image.mpr ⟨v, (H.mem_neighborFinset u v).mpr hadj, h.symm⟩)
  · by_cases hvr : v = r
    · subst hvr
      simp only [Function.update_self, Function.update_of_ne hur]
      intro h
      exact hcol (Finset.mem_image.mpr ⟨u, (H.mem_neighborFinset v u).mpr hadj.symm, h⟩)
    · simp only [Function.update_of_ne hur, Function.update_of_ne hvr]
      exact hc u hur v hvr hadj

/-- Every finite connected cubic triangle-free graph is `3`-colourable (Lovász's proof of Brooks'
theorem specialised to cubic triangle-free graphs). -/
theorem colorable_connected_cubic_triangle_free {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hreg : H.IsRegularOfDegree 3)
    (hno3 : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) :
    ∃ c : W → Fin 3, ∀ u v, H.Adj u v → c u ≠ c v := by
  classical
  have hdeg : ∀ v, H.degree v ≤ 3 := fun v => (hreg v).le
  by_cases hcut : ∃ w : W, ¬ (H.induce ((Finset.univ.erase w : Finset W) : Set W)).Connected
  · obtain ⟨w, hw⟩ := hcut
    let Hw := H.induce ((Finset.univ.erase w : Finset W) : Set W)
    have hex_adj_w : ∀ K' : Hw.ConnectedComponent,
        ∃ v : {z : W // z ∈ (Finset.univ.erase w : Finset W)},
          Hw.connectedComponentMk v = K' ∧ H.Adj v.1 w := by
      intro K'
      obtain ⟨v0, hv0⟩ := K'.exists_rep
      obtain ⟨p⟩ := hconn v0.1 w
      let A : Set W := {z | ∃ h : z ≠ w,
        Hw.connectedComponentMk ⟨z, Finset.mem_erase.mpr ⟨h, Finset.mem_univ z⟩⟩ = K'}
      have hv0A : v0.1 ∈ A := ⟨(Finset.mem_erase.mp v0.2).1, hv0⟩
      have hwA : w ∉ A := fun ⟨h, _⟩ => h rfl
      obtain ⟨x, _, y, _, hxA, hyA, hxy⟩ := walk_exits p hv0A hwA
      obtain ⟨hxw, hxK⟩ := hxA
      by_cases hyw : y = w
      · subst hyw
        exact ⟨⟨x, Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩⟩, hxK, hxy⟩
      · exfalso
        have hEq : Hw.connectedComponentMk ⟨x, Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩⟩ =
            Hw.connectedComponentMk ⟨y, Finset.mem_erase.mpr ⟨hyw, Finset.mem_univ y⟩⟩ :=
          SimpleGraph.ConnectedComponent.eq.mpr ⟨Walk.cons (SimpleGraph.induce_adj.mpr hxy) .nil⟩
        exact hyA ⟨hyw, hEq.symm.trans hxK⟩
    have hcolor_comp : ∀ K : Hw.ConnectedComponent,
        ∃ cK : {v : W // v = w ∨ ∃ h : v ≠ w,
          Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩ = K} → Fin 3,
          cK ⟨w, Or.inl rfl⟩ = 0 ∧
          ∀ a b, H.Adj a.1 b.1 → cK a ≠ cK b := by
      intro K
      let SK : Set W := {v | v = w ∨ ∃ h : v ≠ w,
        Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩ = K}
      have hwSK : w ∈ SK := Or.inl rfl
      have hK_conn : (H.induce SK).Connected := by
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨w, hwSK⟩, fun ⟨x, hx⟩ => ?_⟩
        rcases hx with rfl | ⟨hxw, hKx⟩
        · exact SimpleGraph.Reachable.refl _
        · obtain ⟨v, hvK, hvw⟩ := hex_adj_w K
          have hreach_v : Hw.Reachable v ⟨x, Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩⟩ :=
            SimpleGraph.ConnectedComponent.eq.mp (hvK.trans hKx.symm)
          obtain ⟨p, hp⟩ :=
            (reachable_induce_iff v.2 (Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩)).mp hreach_v
          have hpSK : ∀ z ∈ (Walk.cons hvw.symm p).support, z ∈ SK := by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hwSK
            · have hz_ne : z ≠ w := (Finset.mem_erase.mp (hp z hz')).1
              have hzv : Hw.Reachable v ⟨z, hp z hz'⟩ :=
                (reachable_induce_iff v.2 (hp z hz')).mpr
                  ⟨p.takeUntil z hz', fun a ha => hp a (p.support_takeUntil_subset_support hz' ha)⟩
              exact Or.inr ⟨hz_ne, (SimpleGraph.ConnectedComponent.eq.mpr hzv).symm.trans hvK⟩
          exact (reachable_induce_iff hwSK (Or.inr ⟨hxw, hKx⟩)).mpr ⟨Walk.cons hvw.symm p, hpSK⟩
      have hother_K : ∃ K' : Hw.ConnectedComponent, K' ≠ K := by
        by_contra h
        push Not at h
        apply hw
        obtain ⟨v0, _⟩ := K.exists_rep
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨v0, fun x => SimpleGraph.ConnectedComponent.eq.mp ?_⟩
        rw [h (Hw.connectedComponentMk v0), h (Hw.connectedComponentMk x)]
      obtain ⟨K', hK'ne⟩ := hother_K
      obtain ⟨v', hv'K', hv'w⟩ := hex_adj_w K'
      have hv'notSK : v'.1 ∉ SK := by
        rintro (heq | ⟨_, hK⟩)
        · exact (Finset.mem_erase.mp v'.2).1 heq
        · exact hK'ne (hv'K'.symm.trans hK)
      have hdeg_SK : ∀ z : SK, (H.induce SK).degree z ≤ 3 := by
        intro z
        have hle : ((H.induce SK).neighborFinset z).card ≤ (H.neighborFinset z.1).card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun a ha =>
              (H.mem_neighborFinset _ _).mpr (((H.induce SK).mem_neighborFinset z a).mp ha))
            (fun _ _ _ _ h => Subtype.ext h)
        rw [(H.induce SK).card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hle
        exact hle.trans (hdeg z.1)
      have hdeg_w : (H.induce SK).degree ⟨w, hwSK⟩ ≤ 2 := by
        have hle :
            ((H.induce SK).neighborFinset ⟨w, hwSK⟩).card ≤ ((H.neighborFinset w).erase v'.1).card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun a ha => Finset.mem_erase.mpr ⟨fun h => hv'notSK (h ▸ a.2),
              (H.mem_neighborFinset _ _).mpr
                (((H.induce SK).mem_neighborFinset ⟨w, hwSK⟩ a).mp ha)⟩)
            (fun _ _ _ _ h => Subtype.ext h)
        rw [(H.induce SK).card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((H.mem_neighborFinset w v'.1).mpr hv'w.symm),
          H.card_neighborFinset_eq_degree] at hle
        have := hdeg w
        omega
      obtain ⟨c0, hc0⟩ :=
        colorable_of_exists_deg_le_two (H.induce SK) hK_conn hdeg_SK ⟨w, hwSK⟩ hdeg_w
      exact ⟨fun z => c0 z - c0 ⟨w, hwSK⟩, sub_self _, fun a b hadj heq =>
        hc0 a b hadj (sub_left_inj.mp heq)⟩
    choose cK hcKw hcKprop using hcolor_comp
    have htrans : ∀ {K₁ K₂ : Hw.ConnectedComponent} (h : K₁ = K₂) (x : W)
        (hx₁ : x = w ∨ ∃ hx : x ≠ w,
          Hw.connectedComponentMk ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩ = K₁),
        cK K₁ ⟨x, hx₁⟩ = cK K₂ ⟨x, h ▸ hx₁⟩ := by
      rintro _ _ rfl _ _; rfl
    refine ⟨fun v => if h : v = w then 0 else
      cK (Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩)
        ⟨v, Or.inr ⟨h, rfl⟩⟩, fun u v hadj => ?_⟩
    by_cases huw : u = w
    · subst huw
      have hvw : v ≠ u := (H.ne_of_adj hadj).symm
      simp only [↓reduceDIte, hvw]
      let Kv := Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩⟩
      rw [← hcKw Kv]
      exact hcKprop Kv ⟨u, Or.inl rfl⟩ ⟨v, Or.inr ⟨hvw, rfl⟩⟩ hadj
    · by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceDIte, huw]
        let Ku := Hw.connectedComponentMk ⟨u, Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩⟩
        rw [← hcKw Ku]
        exact hcKprop Ku ⟨u, Or.inr ⟨huw, rfl⟩⟩ ⟨v, Or.inl rfl⟩ hadj
      · simp only [huw, hvw, ↓reduceDIte]
        have hEq : Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩⟩ =
            Hw.connectedComponentMk ⟨u, Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩⟩ :=
          SimpleGraph.ConnectedComponent.eq.mpr
            ⟨Walk.cons (SimpleGraph.induce_adj.mpr hadj.symm) .nil⟩
        rw [htrans hEq v (Or.inr ⟨hvw, rfl⟩)]
        exact hcKprop _ ⟨u, Or.inr ⟨huw, rfl⟩⟩ ⟨v, hEq ▸ Or.inr ⟨hvw, rfl⟩⟩ hadj
  · push Not at hcut
    obtain ⟨u⟩ := hconn.nonempty
    let S' : Finset W := Finset.univ.erase u
    have hS'_conn : (H.induce (S' : Set W)).Connected := hcut u
    by_cases hcut' : ∃ c ∈ S', ¬ (H.induce ((S'.erase c : Finset W) : Set W)).Connected
    · let IsSep (c : W) (C : Finset W) : Prop :=
        c ∈ S' ∧ C.Nonempty ∧ C ⊆ S'.erase c ∧ (S'.erase c \ C).Nonempty ∧
          ∀ a ∈ C, ∀ b ∈ S'.erase c, H.Adj a b → b ∈ C
      have hsep_closed : ∀ c C, IsSep c C →
          ∀ x ∈ S'.erase c, ∀ y ∈ S'.erase c, H.Adj x y → (x ∈ C ↔ y ∈ C) := by
        intro c C hC x hx y hy hadj
        exact ⟨fun h => hC.2.2.2.2 x h y hy hadj, fun h => hC.2.2.2.2 y h x hx hadj.symm⟩
      have hsep_compl_conn :
          ∀ c C, IsSep c C → (H.induce ((S' \ C : Finset W) : Set W)).Connected := by
        intro c C hC
        have hc_in : c ∈ S' \ C :=
          Finset.mem_sdiff.mpr ⟨hC.1, fun h => (Finset.mem_erase.mp (hC.2.2.1 h)).1 rfl⟩
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨c, hc_in⟩, fun ⟨a, ha⟩ => ?_⟩
        have haS' : a ∈ S' := (Finset.mem_sdiff.mp ha).1
        have haC : a ∉ C := (Finset.mem_sdiff.mp ha).2
        obtain ⟨p, hp⟩ := (reachable_induce_iff haS' hC.1).mp (hS'_conn ⟨a, haS'⟩ ⟨c, hC.1⟩)
        let q := p.takeUntil c (Walk.end_mem_support p)
        have hqS' : ∀ z ∈ q.support, z ∈ S' :=
          fun z hz => hp z (p.support_takeUntil_subset_support _ hz)
        have hqC : ∀ z ∈ q.support, z ∈ S' \ C := by
          intro z hz
          refine Finset.mem_sdiff.mpr ⟨hqS' z hz, ?_⟩
          by_cases hzc : z = c
          · subst hzc; exact (Finset.mem_sdiff.mp hc_in).2
          · intro hzC
            exact haC ((walk_takeUntil_stays (hsep_closed c C hC) q hqS'
              (Walk.count_support_takeUntil_eq_one p _) z hz hzc).mpr hzC)
        exact ((reachable_induce_iff ha hc_in).mpr ⟨q, hqC⟩).symm
      have hex_sep_from_cut :
          ∀ c ∈ S', ¬ (H.induce ((S'.erase c : Finset W) : Set W)).Connected →
          ∃ C : Finset W, IsSep c C := by
        intro c hcS' hnc
        by_cases hemp : (S'.erase c).Nonempty
        · let Gc := H.induce ((S'.erase c : Finset W) : Set W)
          obtain ⟨v0, hv0⟩ := hemp
          let K0 := Gc.connectedComponentMk ⟨v0, hv0⟩
          let C : Finset W := (S'.erase c).filter
            (fun v => ∃ h : v ∈ S'.erase c, Gc.connectedComponentMk ⟨v, h⟩ = K0)
          have hCsdiff : (S'.erase c \ C).Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
            apply hnc
            rw [SimpleGraph.connected_iff_exists_forall_reachable]
            refine ⟨⟨v0, hv0⟩, fun ⟨x, hx⟩ => ?_⟩
            obtain ⟨_, _, hEq⟩ := Finset.mem_filter.mp (h hx)
            exact SimpleGraph.ConnectedComponent.eq.mp hEq.symm
          refine ⟨C, hcS', ⟨v0, Finset.mem_filter.mpr ⟨hv0, hv0, rfl⟩⟩, Finset.filter_subset _ _,
            hCsdiff, fun a ha b hb hadj => ?_⟩
          obtain ⟨ha', _, haK⟩ := Finset.mem_filter.mp ha
          have hEq : Gc.connectedComponentMk ⟨a, ha'⟩ = Gc.connectedComponentMk ⟨b, hb⟩ :=
            SimpleGraph.ConnectedComponent.eq.mpr ⟨Walk.cons (SimpleGraph.induce_adj.mpr hadj) .nil⟩
          exact Finset.mem_filter.mpr ⟨hb, hb, hEq.symm.trans haK⟩
        · exfalso
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hcard_er : (S'.erase c).card = 0 := by simp [hemp]
          have hcard_S'1 : S'.card ≤ 1 := by
            have := Finset.card_erase_add_one hcS'; omega
          have hle : 3 ≤ S'.card := by
            have hsub : H.neighborFinset u ⊆ S' := fun z hz =>
              Finset.mem_erase.mpr
                ⟨(H.ne_of_adj ((H.mem_neighborFinset u z).mp hz)).symm, Finset.mem_univ z⟩
            have := Finset.card_le_card hsub
            rwa [H.card_neighborFinset_eq_degree, hreg u] at this
          omega
      have hmin_no_cut : ∀ D : Finset W, ∀ c C, IsSep c C → C ⊆ D →
          (∀ c' C', IsSep c' C' → C' ⊆ D → C.card ≤ C'.card) →
          ∀ x ∈ C, (H.induce ((S'.erase x : Finset W) : Set W)).Connected := by
        intro D c C hC hCD hmin x hxC
        by_contra hnc
        have hxS' : x ∈ S' := Finset.mem_of_mem_erase (hC.2.2.1 hxC)
        let Gx := H.induce ((S'.erase x : Finset W) : Set W)
        have hcomp_sub : S' \ C ⊆ S'.erase x := fun z hz =>
          Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hxC), (Finset.mem_sdiff.mp hz).1⟩
        have hc_in : c ∈ S' \ C :=
          Finset.mem_sdiff.mpr ⟨hC.1, fun h => (Finset.mem_erase.mp (hC.2.2.1 h)).1 rfl⟩
        let K0 := Gx.connectedComponentMk ⟨c, hcomp_sub hc_in⟩
        have hex_other : ∃ y : (S'.erase x : Set W), Gx.connectedComponentMk y ≠ K0 := by
          by_contra h
          push Not at h
          apply hnc
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          exact ⟨⟨c, hcomp_sub hc_in⟩, fun y => SimpleGraph.ConnectedComponent.eq.mp (h y).symm⟩
        obtain ⟨y, hyK⟩ := hex_other
        let C' : Finset W := (S'.erase x).filter (fun v =>
          ∃ h : v ∈ S'.erase x, Gx.connectedComponentMk ⟨v, h⟩ = Gx.connectedComponentMk y)
        have hC'sub_C : C' ⊆ C.erase x := by
          intro v hv
          obtain ⟨hv', _, hvK⟩ := Finset.mem_filter.mp hv
          refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv').1, ?_⟩
          by_contra hvC
          have hv_in : v ∈ S' \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hv', hvC⟩
          obtain ⟨p, hp⟩ := (reachable_induce_iff hc_in hv_in).mp
            (hsep_compl_conn c C hC ⟨c, hc_in⟩ ⟨v, hv_in⟩)
          have hreach : Gx.Reachable ⟨c, hcomp_sub hc_in⟩ ⟨v, hv'⟩ :=
            (reachable_induce_iff (hcomp_sub hc_in) hv').mpr ⟨p, fun z hz => hcomp_sub (hp z hz)⟩
          exact hyK (hvK.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm)
        have hC'sep : IsSep x C' := by
          refine ⟨hxS', ⟨y.1, Finset.mem_filter.mpr ⟨y.2, y.2, rfl⟩⟩, Finset.filter_subset _ _,
            ⟨c, Finset.mem_sdiff.mpr ⟨hcomp_sub hc_in, fun hc' => by
              obtain ⟨_, _, hEq⟩ := Finset.mem_filter.mp hc'
              exact hyK hEq.symm⟩⟩,
            fun a ha b hb hadj => ?_⟩
          obtain ⟨ha', _, haK⟩ := Finset.mem_filter.mp ha
          have hEq : Gx.connectedComponentMk ⟨a, ha'⟩ = Gx.connectedComponentMk ⟨b, hb⟩ :=
            SimpleGraph.ConnectedComponent.eq.mpr ⟨Walk.cons (SimpleGraph.induce_adj.mpr hadj) .nil⟩
          exact Finset.mem_filter.mpr ⟨hb, hb, hEq.symm.trans haK⟩
        have hle := hmin x C' hC'sep (hC'sub_C.trans ((Finset.erase_subset x C).trans hCD))
        have hlt : C'.card < C.card :=
          (Finset.card_le_card hC'sub_C).trans_lt (Finset.card_erase_lt_of_mem hxC)
        omega
      have hu_adj_in : ∀ c C, IsSep c C → ∃ x ∈ C, H.Adj u x := by
        intro c C hC
        obtain ⟨a, haC⟩ := hC.2.1
        have hac : a ≠ c := (Finset.mem_erase.mp (hC.2.2.1 haC)).1
        have huc : u ≠ c := (Finset.mem_erase.mp hC.1).1.symm
        obtain ⟨p, hp⟩ := (reachable_induce_iff
          (Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩)
          (Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩)).mp
          (hcut c ⟨a, Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩⟩
            ⟨u, Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩⟩)
        have huC : u ∉ C :=
          fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hC.2.2.1 h))).1 rfl
        obtain ⟨x, _, y, hy_sup, hxC, hyC, hxy⟩ := walk_exits (A := (C : Set W)) p haC huC
        by_cases hyu : y = u
        · subst hyu; exact ⟨x, hxC, hxy.symm⟩
        · exfalso
          have hyc : y ≠ c := (Finset.mem_erase.mp (hp y hy_sup)).1
          have hyS' : y ∈ S'.erase c := Finset.mem_erase.mpr
            ⟨hyc, Finset.mem_erase.mpr ⟨hyu, Finset.mem_univ y⟩⟩
          exact hyC (hC.2.2.2.2 x hxC y hyS' hxy)
      obtain ⟨c0, hc0S', hc0nc⟩ := hcut'
      obtain ⟨C0, hC0⟩ := hex_sep_from_cut c0 hc0S' hc0nc
      let allSep := (Finset.univ : Finset (W × Finset W)).filter (fun p => IsSep p.1 p.2)
      have hall_ne : allSep.Nonempty := ⟨(c0, C0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0⟩⟩
      obtain ⟨⟨c₁, C₁⟩, h1mem, h1min⟩ := Finset.exists_min_image allSep (fun p => p.2.card) hall_ne
      have hC₁ : IsSep c₁ C₁ := (Finset.mem_filter.mp h1mem).2
      let D : Finset W := S'.erase c₁ \ C₁
      let sepD := allSep.filter (fun p => p.2 ⊆ D)
      have hsepD_ne : sepD.Nonempty := by
        refine ⟨(c₁, D), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.Subset.refl _⟩⟩
        refine ⟨hC₁.1, hC₁.2.2.2.1, Finset.sdiff_subset, ?_, fun a ha b hb hadj => ?_⟩
        · obtain ⟨x, hx⟩ := hC₁.2.1
          exact ⟨x, Finset.mem_sdiff.mpr ⟨hC₁.2.2.1 hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩⟩
        · refine Finset.mem_sdiff.mpr ⟨hb, fun hbC₁ => ?_⟩
          exact (Finset.mem_sdiff.mp ha).2
            (hC₁.2.2.2.2 b hbC₁ a (Finset.mem_sdiff.mp ha).1 hadj.symm)
      obtain ⟨⟨c₂, C₂⟩, h2mem, h2min⟩ := Finset.exists_min_image sepD (fun p => p.2.card) hsepD_ne
      have hC₂ : IsSep c₂ C₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2mem).1).2
      have hC₂D : C₂ ⊆ D := (Finset.mem_filter.mp h2mem).2
      obtain ⟨x, hxC₁, hux⟩ := hu_adj_in c₁ C₁ hC₁
      obtain ⟨y, hyC₂, huy⟩ := hu_adj_in c₂ C₂ hC₂
      have hyD : y ∈ D := hC₂D hyC₂
      have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hyD).2 (h ▸ hxC₁)
      have hnxy : ¬ H.Adj x y := fun h => hno3 u x y hux h huy.symm
      have hx_nocut : (H.induce ((S'.erase x : Finset W) : Set W)).Connected :=
        hmin_no_cut S' c₁ C₁ hC₁ (hC₁.2.2.1.trans (Finset.erase_subset _ _))
          (fun c' C' h' _ => h1min (c', C') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)) x hxC₁
      have hy_nocut : (H.induce ((S'.erase y : Finset W) : Set W)).Connected :=
        hmin_no_cut D c₂ C₂ hC₂ hC₂D
          (fun c' C' h' hsub => h2min (c', C')
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, hsub⟩)) y hyC₂
      have hU_conn : (H.induce (((Finset.univ.erase x).erase y : Finset W) : Set W)).Connected := by
        let U : Finset W := (Finset.univ.erase x).erase y
        have hc₁U : c₁ ∈ U := by
          have h1 : c₁ ≠ x := fun h => (Finset.mem_erase.mp (hC₁.2.2.1 hxC₁)).1 h.symm
          have h2 : c₁ ≠ y := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyD).1).1 h.symm
          exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ c₁⟩⟩
        have hS'_to_c₁ : ∀ a ∈ S', ∀ (hax : a ≠ x) (hay : a ≠ y),
            (H.induce (U : Set W)).Reachable ⟨c₁, hc₁U⟩
              ⟨a, Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, Finset.mem_univ a⟩⟩⟩ := by
          intro a haS' hax hay
          have haU : a ∈ U :=
            Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, Finset.mem_univ a⟩⟩
          by_cases haC₁ : a ∈ C₁
          · have ha_er : a ∈ S'.erase x := Finset.mem_erase.mpr ⟨hax, haS'⟩
            have hc₁_er : c₁ ∈ S'.erase x :=
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hC₁.2.2.1 hxC₁)).1 h.symm, hC₁.1⟩
            obtain ⟨p, hp⟩ := (reachable_induce_iff ha_er hc₁_er).mp (hx_nocut ⟨a, ha_er⟩ ⟨c₁, hc₁_er⟩)
            let q := p.takeUntil c₁ (Walk.end_mem_support p)
            have hqS' : ∀ z ∈ q.support, z ∈ S' :=
              fun z hz => Finset.mem_of_mem_erase (hp z (p.support_takeUntil_subset_support _ hz))
            have hqU : ∀ z ∈ q.support, z ∈ U := by
              intro z hz
              have hzx : z ≠ x :=
                (Finset.mem_erase.mp (hp z (p.support_takeUntil_subset_support _ hz))).1
              have hzy : z ≠ y := by
                intro heq; subst heq
                by_cases hzc : z = c₁
                · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyD).1).1 hzc
                · have hzC₁ : z ∈ C₁ := (walk_takeUntil_stays (hsep_closed c₁ C₁ hC₁) q hqS'
                    (Walk.count_support_takeUntil_eq_one p _) z hz hzc).mp haC₁
                  exact (Finset.mem_sdiff.mp hyD).2 hzC₁
              exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
            exact ((reachable_induce_iff haU hc₁U).mpr ⟨q, hqU⟩).symm
          · have ha_er : a ∈ S'.erase y := Finset.mem_erase.mpr ⟨hay, haS'⟩
            have hc₁_er : c₁ ∈ S'.erase y :=
              Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyD).1).1 h.symm, hC₁.1⟩
            obtain ⟨p, hp⟩ := (reachable_induce_iff ha_er hc₁_er).mp (hy_nocut ⟨a, ha_er⟩ ⟨c₁, hc₁_er⟩)
            let q := p.takeUntil c₁ (Walk.end_mem_support p)
            have hqS' : ∀ z ∈ q.support, z ∈ S' :=
              fun z hz => Finset.mem_of_mem_erase (hp z (p.support_takeUntil_subset_support _ hz))
            have hqU : ∀ z ∈ q.support, z ∈ U := by
              intro z hz
              have hzy : z ≠ y :=
                (Finset.mem_erase.mp (hp z (p.support_takeUntil_subset_support _ hz))).1
              have hzx : z ≠ x := by
                intro heq; subst heq
                by_cases hzc : z = c₁
                · exact (Finset.mem_erase.mp (hC₁.2.2.1 hxC₁)).1 hzc
                · have hzC₁ : z ∉ C₁ := fun h => haC₁ ((walk_takeUntil_stays (hsep_closed c₁ C₁ hC₁)
                    q hqS' (Walk.count_support_takeUntil_eq_one p _) z hz hzc).mpr h)
                  exact hzC₁ hxC₁
              exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
            exact ((reachable_induce_iff haU hc₁U).mpr ⟨q, hqU⟩).symm
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨c₁, hc₁U⟩, fun ⟨a, ha⟩ => ?_⟩
        have hay : a ≠ y := (Finset.mem_erase.mp ha).1
        have hax : a ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        by_cases hau : a = u
        · subst hau
          have hthird : ∃ z ∈ H.neighborFinset a, z ≠ x ∧ z ≠ y := by
            have hcard : 0 < (((H.neighborFinset a).erase x).erase y).card := by
              have h1 := Finset.card_erase_of_mem ((H.mem_neighborFinset a x).mpr hux)
              have h2 := Finset.card_erase_of_mem
                (Finset.mem_erase.mpr ⟨hxy.symm, (H.mem_neighborFinset a y).mpr huy⟩)
              have h3 : (H.neighborFinset a).card = 3 := by
                rw [H.card_neighborFinset_eq_degree, hreg a]
              omega
            obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
            exact ⟨z, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1, (Finset.mem_erase.mp hz).1⟩
          obtain ⟨z, hznb, hzx, hzy⟩ := hthird
          have haz : H.Adj a z := (H.mem_neighborFinset a z).mp hznb
          have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨(H.ne_of_adj haz).symm, Finset.mem_univ z⟩
          exact (hS'_to_c₁ z hzS' hzx hzy).trans
            ⟨Walk.cons (SimpleGraph.induce_adj.mpr haz.symm) .nil⟩
        · exact hS'_to_c₁ a (Finset.mem_erase.mpr ⟨hau, Finset.mem_univ a⟩) hax hay
      exact colorable_of_lovasz_triple H hdeg hux huy hxy hnxy hU_conn
    · push Not at hcut'
      have hnb_u : (H.neighborFinset u).Nonempty := by
        rw [← Finset.card_pos, H.card_neighborFinset_eq_degree, hreg u]; omega
      obtain ⟨v₀, hv₀⟩ := hnb_u
      have huv₀ : H.Adj u v₀ := (H.mem_neighborFinset u v₀).mp hv₀
      have hnb_v₀ : ((H.neighborFinset v₀).erase u).Nonempty := by
        rw [← Finset.card_pos,
          Finset.card_erase_of_mem ((H.mem_neighborFinset v₀ u).mpr huv₀.symm),
          H.card_neighborFinset_eq_degree, hreg v₀]; omega
      obtain ⟨z, hz⟩ := hnb_v₀
      have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
      have hv₀z : H.Adj v₀ z := (H.mem_neighborFinset v₀ z).mp (Finset.mem_of_mem_erase hz)
      have hnuz : ¬ H.Adj u z := fun h => hno3 u v₀ z huv₀ hv₀z h.symm
      have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩
      have hU : (H.induce (((Finset.univ.erase u).erase z : Finset W) : Set W)).Connected :=
        hcut' z hzS'
      exact colorable_of_lovasz_triple H hdeg huv₀.symm hv₀z hzu.symm hnuz hU

/-- Every finite cubic graph of girth at least `4` admits a homomorphism to `cycleGraph 3`. -/
theorem three_cycle_proof (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hg : 4 ≤ G.egirth) :
    Nonempty (G →g cycleGraph 3) := by
  classical
  rw [SimpleGraph.cycleGraph_three_eq_top]
  have hno3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
    intro a b c hab hbc hca
    have hab' : a ≠ b := G.ne_of_adj hab
    have hbc' : b ≠ c := G.ne_of_adj hbc
    have hca' : c ≠ a := G.ne_of_adj hca
    let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
    have hw : w.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨by simp [w, hab', hbc', hca', hab'.symm, hca'.symm]⟩,
        by simp [w], by simp [w, hbc', hca', hab'.symm]⟩
    have hle := hg.trans hw.egirth_le_length
    norm_num [w] at hle
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ f : C → Fin 3, ∀ a b, C.toSimpleGraph.Adj a b → f a ≠ f b := by
    intro C
    have hregC : C.toSimpleGraph.IsRegularOfDegree 3 := by
      intro ⟨v, hv⟩
      have hcard : (C.toSimpleGraph.neighborFinset ⟨v, hv⟩).card = (G.neighborFinset v).card := by
        refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_)
          (fun a _ b _ h => Subtype.ext h) (fun b hb => ?_)
        · exact (G.mem_neighborFinset v a.1).mpr
            ((C.toSimpleGraph.mem_neighborFinset ⟨v, hv⟩ a).mp ha)
        · have hadj : G.Adj v b := (G.mem_neighborFinset v b).mp hb
          have hbC : b ∈ C.supp := SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C hv hadj
          exact ⟨⟨b, hbC⟩, (C.toSimpleGraph.mem_neighborFinset ⟨v, hv⟩ ⟨b, hbC⟩).mpr hadj, rfl⟩
      rw [← C.toSimpleGraph.card_neighborFinset_eq_degree, hcard, G.card_neighborFinset_eq_degree]
      exact hG v
    exact colorable_connected_cubic_triangle_free C.toSimpleGraph C.connected_toSimpleGraph hregC
      (fun a b c hab hbc hca => hno3 a.1 b.1 c.1 hab hbc hca)
  choose f hf using hcomp
  have htrans : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (x : V) (hx : x ∈ C₁.supp),
      f C₁ ⟨x, hx⟩ = f C₂ ⟨x, h ▸ hx⟩ := by
    rintro _ _ rfl _ _; rfl
  refine ⟨⟨fun v => f (G.connectedComponentMk v) ⟨v, rfl⟩, fun {u v} hadj => ?_⟩⟩
  have hEq : G.connectedComponentMk v = G.connectedComponentMk u :=
    SimpleGraph.ConnectedComponent.eq.mpr ⟨Walk.cons hadj.symm .nil⟩
  rw [htrans hEq v rfl]
  exact hf (G.connectedComponentMk u) ⟨u, rfl⟩
    ⟨v, hEq ▸ (rfl : v ∈ (G.connectedComponentMk v).supp)⟩ hadj

end PentagonThreeCycle
