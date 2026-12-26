module

public import PentagonThreeCycle.HomC5Fin5

/-!
# Type-B Tree Decomposition for the Sharp $12/5$ $C_5$-Homomorphism Theorem

For a minimal triangle-free counterexample `G` (`MinC5 G`) to `mad(G) < 12/5 → G →g cycleGraph 5`,
this module establishes the complete structural theory of the Type-B subgraph $\mathcal{B}$:

1. **Minimal counterexample properties (`MinC5`):** $\delta(G) \ge 2$, connectedness,
   $V_{\ge 3} \ne \emptyset$, no loop-threads, `tLen ≤ 2`, no $1$-thread parallel to a $0$-thread,
   `∑ tLen ≤ 3 * deg u - 5` (excluding $(2,2,2)$ and $(2,2,1)$ vertices), and the 8-way
   classification of degree-$3$ vertices.
2. **Claim B1 (`graphB_isAcyclic` & `no_parallel_1threads_VB`):** The $1$-thread graph
   $\mathcal{B}$ on $V_B = \{v \in V_{\ge 3} \mid \text{is211 } v \lor \text{is111 } v\}$ has no
   parallel $1$-threads and is acyclic (via `cycle_nonAdj_colorable` and greedy chord filling).
3. **Claim B2 (`graphB_at_most_one_211`):** Every connected component $T$ of $\mathcal{B}$
   contains at most one $(2,1,1)$-vertex (via `StrongPath` and `strongPath_self_avoid_ge_four`).
4. **Tree dart count (`activeB_dart_counts`):** Every active Type-B tree $T$ on $t \ge 1$ vertices
   has exactly $2(t - 1)$ internal $1$-thread darts and $t + 1$ exiting heavy $1$-thread darts.
5. **Active Type-B Tree Extension Theorems:** `activeTree_one_exit`, `activeTree_two_exits`, and
   `activeTree_three_exits`, translating arbitrary active Type-B tree colourings into `StrongPath`
   transfer matrices for the hub reductions in `PentagonThreeCycle.HomC5`.
-/

@[expose] public section

open SimpleGraph
open scoped Classical

namespace PentagonThreeCycle

/-! ### Part 1: Minimal counterexample bundle `MinC5` -/

/-- A minimal triangle-free counterexample to `G →g cycleGraph 5`: `G` is triangle-free,
admits no homomorphism to `cycleGraph 5`, and every proper induced subgraph does. -/
structure MinC5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  triFree : G.CliqueFree 3
  noHom : IsEmpty (G →g cycleGraph 5)
  propHom : ∀ (S : Finset V), S.card < Fintype.card V →
    Nonempty (G.induce (S : Set V) →g cycleGraph 5)

/-- Compatibility condition between endpoint colours of a thread of length `s ≤ 2` in `C_5`. -/
def threadCompat (s : ℕ) (a b : Fin 5) : Prop :=
  match s with
  | 0 => (cycleGraph 5).Adj a b
  | 1 => ¬ (cycleGraph 5).Adj a b
  | _ => a ≠ b

lemma threadCompat_symm {s : ℕ} {a b : Fin 5} (h : threadCompat s a b) :
    threadCompat s b a := by
  cases s with
  | zero => exact h.symm
  | succ s =>
    cases s with
    | zero => exact fun hba => h hba.symm
    | succ _ => exact h.symm

lemma walkOfLen_of_threadCompat {s : ℕ} (hs : s ≤ 2) {a b : Fin 5} (h : threadCompat s a b) :
    WalkOfLen 2 (s + 1) a b := by
  have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact (walkOfLen_C5_one a b).mpr h
  · exact (walkOfLen_C5_two a b).mpr h
  · exact (walkOfLen_C5_three a b).mpr h

namespace MinC5

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma nonempty (hM : MinC5 G) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hM.noHom.false ⟨fun v => (IsEmpty.false v).elim, fun {u} => (IsEmpty.false u).elim⟩

lemma minDeg_ge_two (hM : MinC5 G) : ∀ v : V, 2 ≤ G.degree v := by
  intro v
  by_contra hlt
  have hv_le : G.degree v ≤ 1 := by omega
  let S : Finset V := Finset.univ.erase v
  have hScard : S.card < Fintype.card V := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have := Fintype.card_pos_iff.mpr hM.nonempty; omega
  obtain ⟨f⟩ := hM.propHom S hScard
  have hcol : ∃ c : Fin 5, ∀ u (huv : G.Adj v u), (cycleGraph 5).Adj c
      (f ⟨u, Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, Finset.mem_univ u⟩⟩) := by
    by_cases h0 : G.degree v = 0
    · refine ⟨0, fun u huv => ?_⟩
      have : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv
      rw [← G.card_neighborFinset_eq_degree] at h0
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    · have h1 : (G.neighborFinset v).card = 1 := by rw [G.card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (by rw [hw]; simp)
      have hwS : w ∈ S := Finset.mem_erase.mpr ⟨(G.ne_of_adj hvw).symm, Finset.mem_univ w⟩
      refine ⟨f ⟨w, hwS⟩ + 1, fun u huv => ?_⟩
      have huw : u = w := by
        have := (G.mem_neighborFinset v u).mpr huv
        rw [hw, Finset.mem_singleton] at this; exact this
      subst huw
      have hsucc : ∀ x : Fin 5, (cycleGraph 5).Adj (x + 1) x := by decide
      exact hsucc (f ⟨u, hwS⟩)
  obtain ⟨c, hc⟩ := hcol
  refine hM.noHom.false ⟨fun x => if hx : x = v then c else f ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩, ?_⟩
  intro a b hab
  by_cases ha : a = v
  · subst ha
    have hb : b ≠ a := (G.ne_of_adj hab).symm
    simp only [↓reduceDIte, hb]
    exact hc b hab
  · by_cases hb : b = v
    · subst hb
      simp only [ha, ↓reduceDIte]
      exact (hc a hab.symm).symm
    · simp only [ha, hb, ↓reduceDIte]
      exact f.map_rel (SimpleGraph.induce_adj.mpr hab)

lemma connected (hM : MinC5 G) : G.Connected := by
  have : Nonempty V := hM.nonempty
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_contra hnr
  let C1 : Finset V := Finset.univ.filter (fun x => G.Reachable u x)
  let C2 : Finset V := Finset.univ.filter (fun x => ¬ G.Reachable u x)
  have hu1 : u ∈ C1 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
  have hv2 : v ∈ C2 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnr⟩
  have h1lt : C1.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card ⟨Finset.subset_univ C1, fun h => by
      have := h (Finset.mem_univ v); exact hnr (Finset.mem_filter.mp this).2⟩
  have h2lt : C2.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card ⟨Finset.subset_univ C2, fun h => by
      have := h (Finset.mem_univ u)
      exact (Finset.mem_filter.mp this).2 (SimpleGraph.Reachable.refl u)⟩
  obtain ⟨f1⟩ := hM.propHom C1 h1lt
  obtain ⟨f2⟩ := hM.propHom C2 h2lt
  refine hM.noHom.false ⟨fun x => if hx : G.Reachable u x then
      f1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    else f2 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩, ?_⟩
  intro a b hab
  by_cases ha : G.Reachable u a
  · have hb : G.Reachable u b := ha.trans hab.reachable
    simp only [ha, hb, ↓reduceDIte]
    exact f1.map_rel (SimpleGraph.induce_adj.mpr hab)
  · have hb : ¬ G.Reachable u b := fun hb => ha (hb.trans hab.symm.reachable)
    simp only [ha, hb, ↓reduceDIte]
    exact f2.map_rel (SimpleGraph.induce_adj.mpr hab)

lemma V3_nonempty (hM : MinC5 G) : (V3 G).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hreg2 : G.IsRegularOfDegree 2 := by
    intro v
    have h2 := hM.minDeg_ge_two v
    have hlt : ¬ 3 ≤ G.degree v := fun h3 => by
      have : v ∈ V3 G := (mem_V3 G).mpr h3
      rw [hemp] at this; simp at this
    omega
  obtain ⟨iso⟩ := iso_cycleGraph_of_connected_two_regular G hM.connected hreg2
  have hge3 : 3 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := hM.nonempty
    have hlt := G.degree_lt_card_verts v₀
    have := hreg2 v₀; omega
  have hne3 : Fintype.card V ≠ 3 := by
    intro h3
    have hclique : ¬ G.CliqueFree 3 := by
      rw [SimpleGraph.CliqueFree]
      push Not
      refine ⟨Finset.univ, ?_, by rw [Finset.card_univ, h3]⟩
      intro a _ b _ hab
      have hne_iso : iso a ≠ iso b := fun h => hab (iso.injective h)
      have hadj_c3 : (cycleGraph (Fintype.card V)).Adj (iso a) (iso b) := by
        rw [SimpleGraph.cycleGraph_adj']
        have ha : (iso a).val < 3 := by have := (iso a).isLt; omega
        have hb : (iso b).val < 3 := by have := (iso b).isLt; omega
        have hne : (iso a).val ≠ (iso b).val := fun h => hne_iso (Fin.ext h)
        rw [Fin.val_sub, Fin.val_sub]
        generalize (iso a).val = x at ha hne ⊢
        generalize (iso b).val = y at hb hne ⊢
        rw [h3]; omega
      exact iso.map_rel_iff.mp hadj_c3
    exact hclique hM.triFree
  have hge4 : 4 ≤ Fintype.card V := by omega
  have hpar : Even (Fintype.card V) ∨ 2 * 2 + 1 ≤ Fintype.card V := by
    by_cases h4 : Fintype.card V = 4
    · left; rw [h4]; exact ⟨2, rfl⟩
    · right; omega
  obtain ⟨hc⟩ := hom_cycleGraph_odd_of_even_or_ge (by omega : 1 ≤ 2) hge3 hpar
  exact hM.noHom.false (hc.comp iso.toHom)

lemma no_loop_thread (hM : MinC5 G) {u y : V} (hu : u ∈ V3 G) (huy : G.Adj u y) :
    otherEnd G u y ≠ u := by
  intro hloop
  have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp hu
  obtain ⟨c, hc, hclen⟩ := loop_thread_isCycle G hM.minDeg_ge_two hu3 huy hloop
  have hne3 : c.length ≠ 3 := by
    intro h3
    -- A cycle of length 3 in G forms a triangle, contradicting triFree!
    have hv0 : c.getVert 0 = u := Walk.getVert_zero c
    have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
    have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have h23 : G.Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
    have h3eq : c.getVert 3 = c.getVert 0 := by
      rw [← h3, Walk.getVert_length, Walk.getVert_zero]
    rw [h3eq] at h23
    let S : Finset V := {c.getVert 0, c.getVert 1, c.getVert 2}
    have hne01 : c.getVert 0 ≠ c.getVert 1 := G.ne_of_adj h01
    have hne12 : c.getVert 1 ≠ c.getVert 2 := G.ne_of_adj h12
    have hne20 : c.getVert 2 ≠ c.getVert 0 := G.ne_of_adj h23
    have hclique : G.IsNClique 3 S := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact h01
        · exact h23.symm
        · exact h01.symm
        · exact absurd rfl hab
        · exact h12
        · exact h23
        · exact h12.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
        rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne01, hne20.symm⟩
    exact hM.triFree S hclique
  have hge4 : 4 ≤ tLen G u y + 1 := by
    have := hc.three_le_length; omega
  have hlen1 : 1 ≤ tLen G u y := by omega
  let I := (threadInternals G u y).toFinset
  have hI_nonempty : I.Nonempty := by
    refine ⟨(threadPair G u y 0).2, ?_⟩
    simp only [I, List.mem_toFinset, threadInternals, List.mem_map, List.mem_range]
    exact ⟨0, by omega, rfl⟩
  have hcard_lt : (Finset.univ \ I).card < Fintype.card V := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have := Finset.card_pos.mpr hI_nonempty
    have := Finset.card_le_univ I; omega
  obtain ⟨f⟩ := hM.propHom (Finset.univ \ I) hcard_lt
  have hu_notI : u ∉ I := by
    simp only [I, List.mem_toFinset, threadInternals, List.mem_map, List.mem_range]
    rintro ⟨j, hj, heq⟩
    have := (tLen_spec G hM.minDeg_ge_two hu3 huy).2 j hj; rw [heq] at this; omega
  have hu_out : u ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notI⟩
  have hv_out : otherEnd G u y ∈ Finset.univ \ I := hloop.symm ▸ hu_out
  exact hM.noHom.false (extend_single_thread G hM.minDeg_ge_two hu3 huy hlen1 f hu_out hv_out
    (walkOfLen_C5_ge_four hge4 _ _)).some

lemma tLen_le_two (hM : MinC5 G) {u y : V} (hu : u ∈ V3 G) (huy : G.Adj u y) :
    tLen G u y ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ tLen G u y := by omega
  have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp hu
  let I := (threadInternals G u y).toFinset
  have hI_nonempty : I.Nonempty := by
    refine ⟨(threadPair G u y 0).2, ?_⟩
    simp only [I, List.mem_toFinset, threadInternals, List.mem_map, List.mem_range]
    exact ⟨0, by omega, rfl⟩
  have hcard_lt : (Finset.univ \ I).card < Fintype.card V := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have := Finset.card_pos.mpr hI_nonempty
    have := Finset.card_le_univ I; omega
  obtain ⟨f⟩ := hM.propHom (Finset.univ \ I) hcard_lt
  have hnotI : ∀ v ∈ V3 G, v ∉ I := by
    intro v hv
    simp only [I, List.mem_toFinset, threadInternals, List.mem_map, List.mem_range]
    rintro ⟨j, hj, heq⟩
    have h2 := (tLen_spec G hM.minDeg_ge_two hu3 huy).2 j hj
    have h3 := (mem_V3 G).mp hv; rw [heq] at h2; omega
  have hu_out : u ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnotI u hu⟩
  have hv_out : otherEnd G u y ∈ Finset.univ \ I :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotI _ ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two hu3 huy).1)⟩
  exact hM.noHom.false (extend_single_thread G hM.minDeg_ge_two hu3 huy (by omega) f hu_out hv_out
    (walkOfLen_C5_ge_four (by omega) _ _)).some

/-- In a triangle-free minimal counterexample, a `1`-thread cannot connect two adjacent vertices. -/
lemma no_1thread_of_adj (hM : MinC5 G) {u y : V} (hu : u ∈ V3 G) (huy : G.Adj u y)
    (ht1 : tLen G u y = 1) : ¬ G.Adj u (otherEnd G u y) := by
  intro hadj
  have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp hu
  have hyv : G.Adj y (otherEnd G u y) := by
    have h1 := threadPair_adj G huy 1
    rw [threadPair_fst_succ G hM.minDeg_ge_two hu3 huy (by omega), threadPair_zero] at h1
    simpa [otherEnd, ht1] using h1
  let v := otherEnd G u y
  have hne_uy : u ≠ y := G.ne_of_adj huy
  have hne_yv : y ≠ v := G.ne_of_adj hyv
  have hne_uv : u ≠ v := G.ne_of_adj hadj
  have hclique : G.IsNClique 3 ({u, y, v} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact huy
      · exact hadj
      · exact huy.symm
      · exact absurd rfl hab
      · exact hyv
      · exact hadj.symm
      · exact hyv.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hne_yv]
      simp [hne_uy, hne_uv]
  exact hM.triFree _ hclique

/-- Any nonempty `X ⊆ V3 G` yields a `C_5`-homomorphism on `G \ delSet G X`. -/
lemma hom_delSet (hM : MinC5 G) {X : Finset V} (hXne : X.Nonempty) :
    Nonempty (G.induce ((Finset.univ \ delSet G X : Finset V) : Set V) →g cycleGraph 5) := by
  have hdel_ne : (delSet G X).Nonempty := by
    obtain ⟨u, hu⟩ := hXne
    exact ⟨u, (mem_delSet G X).mpr (Or.inl hu)⟩
  have hcard_lt : (Finset.univ \ delSet G X).card < Fintype.card V := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have := Finset.card_pos.mpr hdel_ne
    have := Finset.card_le_univ (delSet G X); omega
  exact hM.propHom (Finset.univ \ delSet G X) hcard_lt

/-- Any vertex `v ∈ V3 G \ X` lies in `Finset.univ \ delSet G X`. -/
lemma mem_sdiff_delSet_of_V3 (hM : MinC5 G) {X : Finset V} (hX : X ⊆ V3 G)
    {v : V} (hv3 : v ∈ V3 G) (hvX : v ∉ X) : v ∈ Finset.univ \ delSet G X := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hdel => ?_⟩
  rcases (mem_delSet G X).mp hdel with h | ⟨u, huX, y, huy, hmem⟩
  · exact hvX h
  · simp only [threadInternals, List.mem_map, List.mem_range] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    have h2 := (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (hX huX)) huy).2 j hj
    have h3 := (mem_V3 G).mp hv3; omega

/-- Master contradiction principle for reducible configurations `X ⊆ V3 G`:
no colouring `c : V → Fin 5` agreeing with `f` outside `delSet G X` can satisfy `threadCompat`
on all threads incident to `X`. -/
lemma no_extend_X (hM : MinC5 G) {X : Finset V} (hX : X ⊆ V3 G)
    (f : G.induce ((Finset.univ \ delSet G X : Finset V) : Set V) →g cycleGraph 5)
    (c : V → Fin 5)
    (hc_out : ∀ (v : V) (hv : v ∈ Finset.univ \ delSet G X), c v = f ⟨v, hv⟩)
    (hc_threads : ∀ u ∈ X, ∀ y, G.Adj u y →
      threadCompat (tLen G u y) (c u) (c (otherEnd G u y))) : False := by
  exact hM.noHom.false (extend_from_X G hM.minDeg_ge_two X hX f c hc_out
    fun u hu y huy => walkOfLen_of_threadCompat (hM.tLen_le_two (hX hu) huy)
      (hc_threads u hu y huy)).some

/-- Convenience form of `no_extend_X` where `c` is defined only on `X` and extended by `f`
automatically outside `delSet G X` (and arbitrary on internal degree-`2` vertices). -/
lemma no_extend_on_X (hM : MinC5 G) {X : Finset V} (hX : X ⊆ V3 G)
    (f : G.induce ((Finset.univ \ delSet G X : Finset V) : Set V) →g cycleGraph 5)
    (cX : V → Fin 5)
    (hc_int : ∀ u ∈ X, ∀ y, G.Adj u y → otherEnd G u y ∈ X →
      threadCompat (tLen G u y) (cX u) (cX (otherEnd G u y)))
    (hc_ext : ∀ u (hu : u ∈ X) y (huy : G.Adj u y) (hout : otherEnd G u y ∉ X),
      threadCompat (tLen G u y) (cX u)
        (f ⟨otherEnd G u y, hM.mem_sdiff_delSet_of_V3 hX
          ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (hX hu)) huy).1)
          hout⟩)) : False := by
  let c : V → Fin 5 := fun v =>
    if hv : v ∈ Finset.univ \ delSet G X then f ⟨v, hv⟩ else cX v
  refine hM.no_extend_X hX f c (fun v hv => by simp only [c, hv, ↓reduceDIte]) fun u hu y huy => ?_
  have hu_not : u ∉ Finset.univ \ delSet G X :=
    fun h => (Finset.mem_sdiff.mp h).2 ((mem_delSet G X).mpr (Or.inl hu))
  have hcu : c u = cX u := by simp only [c, hu_not, ↓reduceDIte]
  rw [hcu]
  by_cases hend : otherEnd G u y ∈ X
  · have hend_not : otherEnd G u y ∉ Finset.univ \ delSet G X :=
      fun h => (Finset.mem_sdiff.mp h).2 ((mem_delSet G X).mpr (Or.inl hend))
    simp only [c, hend_not, ↓reduceDIte]
    exact hc_int u hu y huy hend
  · have hend_out := hM.mem_sdiff_delSet_of_V3 hX
      ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (hX hu)) huy).1) hend
    simp only [c, hend_out, ↓reduceDIte]
    exact hc_ext u hu y huy hend

/-- Single-vertex reduction: every `u ∈ V3 G` satisfies `∑ y ∈ N(u), tLen u y ≤ 3 * deg u - 5`.
In particular, degree-`3` vertices have `∑ tLen ≤ 4`, forbidding `(2,2,2)` and `(2,2,1)`. -/
lemma sum_tLen_le (hM : MinC5 G) {u : V} (hu : u ∈ V3 G) :
    ∑ y ∈ G.neighborFinset u, tLen G u y ≤ 3 * G.degree u - 5 := by
  by_contra hgt
  have hu3 : 3 ≤ G.degree u := (mem_V3 G).mp hu
  have hX : ({u} : Finset V) ⊆ V3 G := Finset.singleton_subset_iff.mpr hu
  obtain ⟨f⟩ := hM.hom_delSet (Finset.singleton_nonempty u)
  let extCol : ∀ y ∈ G.neighborFinset u, Fin 5 := fun y hy =>
    let huy := (G.mem_neighborFinset u y).mp hy
    f ⟨otherEnd G u y, hM.mem_sdiff_delSet_of_V3 hX
      ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two hu3 huy).1)
      (by simp [hM.no_loop_thread hu huy])⟩
  let forb : V → Finset (Fin 5) := fun y =>
    if hy : y ∈ G.neighborFinset u then
      Finset.univ.filter (fun col => ¬ threadCompat (tLen G u y) col (extCol y hy))
    else ∅
  have hforb_card : ∀ y ∈ G.neighborFinset u, (forb y).card = 3 - tLen G u y := by
    intro y hy
    simp only [forb, hy, ↓reduceDIte]
    have hle := hM.tLen_le_two hu ((G.mem_neighborFinset u y).mp hy)
    have hcases : tLen G u y = 0 ∨ tLen G u y = 1 ∨ tLen G u y = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0]; simp only [threadCompat]
      have : ∀ a : Fin 5, (Finset.univ.filter (fun col => ¬ (cycleGraph 5).Adj col a)).card = 3 := by decide
      exact this _
    · rw [h1]; simp only [threadCompat, not_not]
      have : ∀ a : Fin 5, (Finset.univ.filter (fun col => (cycleGraph 5).Adj col a)).card = 2 := by decide
      exact this _
    · rw [h2]; simp only [threadCompat, not_not]
      have : ∀ a : Fin 5, (Finset.univ.filter (fun col => col = a)).card = 1 := by decide
      exact this _
  let bad := (G.neighborFinset u).biUnion forb
  have hbad_lt : bad.card < 5 := by
    have h1 : bad.card ≤ ∑ y ∈ G.neighborFinset u, (forb y).card := Finset.card_biUnion_le
    have h2 : ∑ y ∈ G.neighborFinset u, (forb y).card =
        ∑ y ∈ G.neighborFinset u, (3 - tLen G u y) :=
      Finset.sum_congr rfl fun y hy => hforb_card y hy
    have h3 : (∑ y ∈ G.neighborFinset u, (3 - tLen G u y)) +
        ∑ y ∈ G.neighborFinset u, tLen G u y = 3 * G.degree u := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ y ∈ G.neighborFinset u, (3 - tLen G u y) + tLen G u y = 3 := by
        intro y hy
        have := hM.tLen_le_two hu ((G.mem_neighborFinset u y).mp hy); omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        G.card_neighborFinset_eq_degree, mul_comm]
    omega
  have hne : (Finset.univ \ bad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
    have : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    omega
  obtain ⟨col, hcol⟩ := hne
  have hcol_not : col ∉ bad := (Finset.mem_sdiff.mp hcol).2
  refine hM.no_extend_on_X hX f (fun _ => col) ?_ ?_
  · intro u' hu' y huy hend
    rw [Finset.mem_singleton.mp hu'] at huy hend
    exact absurd (Finset.mem_singleton.mp hend) (hM.no_loop_thread hu huy)
  · intro u' hu' y huy hout
    have hu'eq : u' = u := Finset.mem_singleton.mp hu'
    subst hu'eq
    have hy : y ∈ G.neighborFinset u' := (G.mem_neighborFinset u' y).mpr huy
    by_contra hnc
    apply hcol_not
    refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
    simp only [forb, hy, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnc

end MinC5

/-! ### Part 2: Classification of degree-`3` vertices -/

/-- Number of incident darts of vertex `u` with thread length equal to `s`. -/
noncomputable def cntLen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (s : ℕ) : ℕ :=
  ((G.neighborFinset u).filter (fun y => tLen G u y = s)).card

def is220 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  G.degree u = 3 ∧ cntLen G u 2 = 2 ∧ cntLen G u 0 = 1

def is211 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  G.degree u = 3 ∧ cntLen G u 2 = 1 ∧ cntLen G u 1 = 2

def is111 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  G.degree u = 3 ∧ cntLen G u 1 = 3

def is210 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  G.degree u = 3 ∧ cntLen G u 2 = 1 ∧ cntLen G u 1 = 1 ∧ cntLen G u 0 = 1

def is200 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  G.degree u = 3 ∧ cntLen G u 2 = 1 ∧ cntLen G u 0 = 2

def is110 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  G.degree u = 3 ∧ cntLen G u 1 = 2 ∧ cntLen G u 0 = 1

def is100 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  G.degree u = 3 ∧ cntLen G u 1 = 1 ∧ cntLen G u 0 = 2

def is000 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  G.degree u = 3 ∧ cntLen G u 0 = 3

lemma cntLen_sum_eq_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u : V} (hu : u ∈ V3 G) :
    cntLen G u 0 + cntLen G u 1 + cntLen G u 2 = G.degree u := by
  unfold cntLen
  set N := G.neighborFinset u
  have hpart : N = N.filter (fun y => tLen G u y = 0) ∪
      (N.filter (fun y => tLen G u y = 1) ∪ N.filter (fun y => tLen G u y = 2)) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hy
      have hle := hM.tLen_le_two hu ((G.mem_neighborFinset u y).mp hy)
      have : tLen G u y = 0 ∨ tLen G u y = 1 ∨ tLen G u y = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (Or.inl ⟨hy, h⟩)
      · exact Or.inr (Or.inr ⟨hy, h⟩)
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hd12 : Disjoint (N.filter (fun y => tLen G u y = 1)) (N.filter (fun y => tLen G u y = 2)) :=
    Finset.disjoint_left.mpr fun y h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hd0 : Disjoint (N.filter (fun y => tLen G u y = 0))
      (N.filter (fun y => tLen G u y = 1) ∪ N.filter (fun y => tLen G u y = 2)) :=
    Finset.disjoint_left.mpr fun y h0 h12 => by
      have a := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have b := (Finset.mem_filter.mp h1).2; omega
      · have b := (Finset.mem_filter.mp h2).2; omega
  have hcard : N.card = (N.filter (fun y => tLen G u y = 0)).card +
      ((N.filter (fun y => tLen G u y = 1)).card + (N.filter (fun y => tLen G u y = 2)).card) := by
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12]
  rw [G.card_neighborFinset_eq_degree] at hcard
  omega

lemma sum_tLen_eq_cntLen {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u : V} (hu : u ∈ V3 G) :
    ∑ y ∈ G.neighborFinset u, tLen G u y = cntLen G u 1 + 2 * cntLen G u 2 := by
  unfold cntLen
  set N := G.neighborFinset u
  have h1 : ∀ y ∈ N, tLen G u y = (if tLen G u y = 1 then 1 else 0) +
      (if tLen G u y = 2 then 2 else 0) := by
    intro y hy
    have hle := hM.tLen_le_two hu ((G.mem_neighborFinset u y).mp hy)
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have s1 : ∑ y ∈ N, (if tLen G u y = 1 then 1 else 0) =
      (N.filter (fun y => tLen G u y = 1)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
  have s2 : ∑ y ∈ N, (if tLen G u y = 2 then 2 else 0) =
      2 * (N.filter (fun y => tLen G u y = 2)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [s1, s2]

lemma deg3_cases {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u : V} (hdeg : G.degree u = 3) :
    is220 G u ∨ is211 G u ∨ is111 G u ∨ is210 G u ∨ is200 G u ∨
      is110 G u ∨ is100 G u ∨ is000 G u := by
  have hu : u ∈ V3 G := (mem_V3 G).mpr (by omega)
  have hsum := cntLen_sum_eq_deg hM hu
  have hle := hM.sum_tLen_le hu
  rw [sum_tLen_eq_cntLen hM hu, hdeg] at hle
  rw [hdeg] at hsum
  unfold is220 is211 is111 is210 is200 is110 is100 is000
  omega

/-- Helper: a `0`-thread from `u` has `otherEnd G u y = y`. -/
lemma otherEnd_of_tLen_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u y : V} (h0 : tLen G u y = 0) :
    otherEnd G u y = y := by
  rw [otherEnd, h0, threadPair_zero]

/-- Helper: `G.Adj u v` between vertices of `V3 G` gives `tLen G u v = 0`. -/
lemma tLen_zero_of_adj_V3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u v : V} (hu : u ∈ V3 G) (hv : v ∈ V3 G) (huv : G.Adj u v) :
    tLen G u v = 0 := by
  rw [tLen_eq_zero_iff G hδ ((mem_V3 G).mp hu) huv]
  exact (mem_V3 G).mp hv

/-! ### Part 3: Type-B subgraph `graphB`, Claim B1 (`graphB_isAcyclic`), Claim B2 (`graphB_at_most_one_211`) -/

/-- The Type-B vertex set: degree-`3` vertices of type `(2, 1, 1)` or `(1, 1, 1)`. -/
noncomputable def VB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (V3 G).filter (fun v => is211 G v ∨ is111 G v)

lemma mem_VB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} :
    v ∈ VB G ↔ is211 G v ∨ is111 G v := by
  simp only [VB, Finset.mem_filter, mem_V3, and_iff_right_iff_imp]
  rintro (h | h) <;> have := h.1 <;> omega

lemma VB_subset_V3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : VB G ⊆ V3 G :=
  Finset.filter_subset _ _

/-- Every vertex in `VB G` has no `0`-threads. -/
lemma tLen_ne_zero_of_mem_VB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u y : V}
    (hu : u ∈ VB G) (huy : G.Adj u y) : 1 ≤ tLen G u y := by
  have hu3 := VB_subset_V3 G hu
  have hsum := cntLen_sum_eq_deg hM hu3
  have h0 : cntLen G u 0 = 0 := by
    rcases (mem_VB G).mp hu with h | h <;> (have := h.1; have := h.2; omega)
  by_contra hlt
  have ht0 : tLen G u y = 0 := by omega
  have hmem : y ∈ (G.neighborFinset u).filter (fun z => tLen G u z = 0) :=
    Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, ht0⟩
  have hpos : 0 < cntLen G u 0 := Finset.card_pos.mpr ⟨y, hmem⟩
  omega

/-- The Type-B `1`-thread graph on `V`: `u ~_B v` iff `u, v ∈ VB G` and there is a `1`-thread
joining `u` and `v`. -/
noncomputable def graphB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) : SimpleGraph V where
  Adj u v := u ∈ VB G ∧ v ∈ VB G ∧ ∃ y, G.Adj u y ∧ tLen G u y = 1 ∧ otherEnd G u y = v
  symm := ⟨fun u v ⟨hu, hv, y, huy, ht1, hend⟩ => by
    refine ⟨hv, hu, otherPrev G u y, ?_, ?_, ?_⟩
    · rw [← hend]; exact otherDart_adj G huy
    · rw [← hend, tLen_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) huy, ht1]
    · have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) huy
      rw [← hend]; exact congrArg Prod.fst ho⟩
  loopless := ⟨fun u ⟨hu, _, y, huy, _, hend⟩ => hM.no_loop_thread (VB_subset_V3 G hu) huy hend⟩

lemma graphB_adj_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u v : V} :
    (graphB G hM).Adj u v ↔
      u ∈ VB G ∧ v ∈ VB G ∧ ∃ y, G.Adj u y ∧ tLen G u y = 1 ∧ otherEnd G u y = v :=
  Iff.rfl

/-- **Claim B1 (no parallel `1`-threads in `VB G`):** Distinct `1`-thread darts from `u ∈ VB G`
cannot both end at the same vertex `v ∈ VB G`. -/
lemma no_parallel_1threads_VB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {u v y₁ y₂ : V} (hu : u ∈ VB G) (hv : v ∈ VB G)
    (hy₁ : G.Adj u y₁) (hy₂ : G.Adj u y₂) (hne : y₁ ≠ y₂)
    (ht₁ : tLen G u y₁ = 1) (ht₂ : tLen G u y₂ = 1)
    (he₁ : otherEnd G u y₁ = v) (he₂ : otherEnd G u y₂ = v) : False := by
  have huv : u ≠ v := (he₁ ▸ hM.no_loop_thread (VB_subset_V3 G hu) hy₁).symm
  let X : Finset V := {u, v}
  have hX : X ⊆ V3 G := by
    intro x hx
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact VB_subset_V3 G ‹_›
  obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨u, by simp [X]⟩
  have hdu : G.degree u = 3 := by rcases (mem_VB G).mp hu with h | h <;> exact h.1
  have hdv : G.degree v = 3 := by rcases (mem_VB G).mp hv with h | h <;> exact h.1
  -- The two incoming darts at v from y1, y2 are distinct!
  let z₁ := otherPrev G u y₁
  let z₂ := otherPrev G u y₂
  have hz₁_adj : G.Adj v z₁ := by rw [← he₁]; exact otherDart_adj G hy₁
  have hz₂_adj : G.Adj v z₂ := by rw [← he₂]; exact otherDart_adj G hy₂
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    have h1 := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₁
    have h2 := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₂
    have hback : otherDart G (otherEnd G u y₁) (otherPrev G u y₁) =
        otherDart G (otherEnd G u y₂) (otherPrev G u y₂) := by rw [he₁, he₂, show otherPrev G u y₁ = otherPrev G u y₂ from heq]
    rw [h1, h2] at hback
    exact hne (congrArg Prod.snd hback)
  -- Each of u and v has a unique 3rd dart!
  have hrem_u : ((G.neighborFinset u) \ {y₁, y₂}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact (G.mem_neighborFinset u _).mpr ‹_›),
      G.card_neighborFinset_eq_degree, hdu, Finset.card_pair hne]
  have hrem_v : ((G.neighborFinset v) \ {z₁, z₂}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr ‹_›),
      G.card_neighborFinset_eq_degree, hdv, Finset.card_pair hz_ne]
  obtain ⟨yu, hyu_eq⟩ := Finset.card_eq_one.mp hrem_u
  obtain ⟨zv, hzv_eq⟩ := Finset.card_eq_one.mp hrem_v
  have hyu_mem : yu ∈ (G.neighborFinset u) \ {y₁, y₂} := by rw [hyu_eq]; simp
  have hzv_mem : zv ∈ (G.neighborFinset v) \ {z₁, z₂} := by rw [hzv_eq]; simp
  have hyu_adj : G.Adj u yu := (G.mem_neighborFinset u yu).mp (Finset.mem_sdiff.mp hyu_mem).1
  have hzv_adj : G.Adj v zv := (G.mem_neighborFinset v zv).mp (Finset.mem_sdiff.mp hzv_mem).1
  have hyu_all : ∀ y, G.Adj u y → y = y₁ ∨ y = y₂ ∨ y = yu := by
    intro y hy
    by_cases h12 : y ∈ ({y₁, y₂} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h12
      rcases h12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have : y ∈ (G.neighborFinset u) \ {y₁, y₂} :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u y).mpr hy, h12⟩
      rw [hyu_eq, Finset.mem_singleton] at this
      exact Or.inr (Or.inr this)
  have hzv_all : ∀ z, G.Adj v z → z = z₁ ∨ z = z₂ ∨ z = zv := by
    intro z hz
    by_cases h12 : z ∈ ({z₁, z₂} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h12
      rcases h12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have : z ∈ (G.neighborFinset v) \ {z₁, z₂} :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v z).mpr hz, h12⟩
      rw [hzv_eq, Finset.mem_singleton] at this
      exact Or.inr (Or.inr this)
  by_cases hconn : otherEnd G u yu = v
  · -- The 3rd thread ALSO connects u and v! Color u = 0, v = 2 (both non-adj AND distinct)!
    have h02 : ∀ s, 1 ≤ s → threadCompat s (0 : Fin 5) 2 := by
      intro s hs
      cases s with
      | zero => omega
      | succ s => cases s with
        | zero => simp [threadCompat]; decide
        | succ _ => simp [threadCompat]
    have hzv_end : otherEnd G v zv = u := by
      have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hyu_adj
      have hpr_adj : G.Adj v (otherPrev G u yu) := by rw [← hconn]; exact otherDart_adj G hyu_adj
      rcases hzv_all (otherPrev G u yu) hpr_adj with h1 | h2 | h3
      · exfalso
        have hback : otherDart G (otherEnd G u yu) (otherPrev G u yu) =
            otherDart G (otherEnd G u y₁) (otherPrev G u y₁) := by rw [hconn, he₁, h1]
        rw [ho, otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₁] at hback
        exact (Finset.mem_sdiff.mp hyu_mem).2 (Finset.mem_insert.mpr (Or.inl (congrArg Prod.snd hback)))
      · exfalso
        have hback : otherDart G (otherEnd G u yu) (otherPrev G u yu) =
            otherDart G (otherEnd G u y₂) (otherPrev G u y₂) := by rw [hconn, he₂, h2]
        rw [ho, otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₂] at hback
        exact (Finset.mem_sdiff.mp hyu_mem).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Prod.snd hback))))
      · rw [← h3, ← hconn]; exact congrArg Prod.fst ho
    refine hM.no_extend_on_X hX f (fun x => if x = u then 0 else 2) ?_ ?_
    · intro a ha y hay hend
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · have hne_end : otherEnd G a y ≠ a := hM.no_loop_thread (VB_subset_V3 G hu) hay
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hend
        have hv_eq : otherEnd G a y = v := hend.resolve_left hne_end
        simp only [↓reduceIte, hv_eq, huv.symm]
        exact h02 _ (tLen_ne_zero_of_mem_VB hM hu hay)
      · have hne_end : otherEnd G a y ≠ a := hM.no_loop_thread (VB_subset_V3 G hv) hay
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hend
        have hu_eq : otherEnd G a y = u := hend.resolve_right hne_end
        simp only [huv.symm, ↓reduceIte, hu_eq]
        exact threadCompat_symm (h02 _ (tLen_ne_zero_of_mem_VB hM hv hay))
    · intro a ha y hay hout
      exfalso
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at ha hout
      push Not at hout
      rcases ha with rfl | rfl
      · rcases hyu_all y hay with rfl | rfl | rfl
        · exact hout.2 he₁
        · exact hout.2 he₂
        · exact hout.2 hconn
      · rcases hzv_all y hay with rfl | rfl | rfl
        · have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₁
          exact hout.1 (by rw [← he₁] at *; exact congrArg Prod.fst ho)
        · have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₂
          exact hout.1 (by rw [← he₂] at *; exact congrArg Prod.fst ho)
        · exact hout.1 hzv_end
  · -- The 3rd darts yu, zv both leave X! Each forbids at most 2 colours (tLen ≥ 1).
    have hyu_out : otherEnd G u yu ∉ X := by
      simp only [X, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hM.no_loop_thread (VB_subset_V3 G hu) hyu_adj h
      · exact hconn h
    have hzv_out : otherEnd G v zv ∉ X := by
      simp only [X, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · apply hconn
        have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hv)) hzv_adj
        have hpr_adj : G.Adj u (otherPrev G v zv) := by rw [← h]; exact otherDart_adj G hzv_adj
        rcases hyu_all (otherPrev G v zv) hpr_adj with h1 | h2 | h3
        · exfalso
          have ho1 := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₁
          have hz1_end : otherEnd G v z₁ = u := by rw [← he₁]; exact congrArg Prod.fst ho1
          have hz1_pr : otherPrev G v z₁ = y₁ := by rw [← he₁]; exact congrArg Prod.snd ho1
          have hback : otherDart G (otherEnd G v zv) (otherPrev G v zv) =
              otherDart G (otherEnd G v z₁) (otherPrev G v z₁) := by rw [h, hz1_end, h1, hz1_pr]
          rw [ho, otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hv)) hz₁_adj] at hback
          exact (Finset.mem_sdiff.mp hzv_mem).2 (Finset.mem_insert.mpr (Or.inl (congrArg Prod.snd hback)))
        · exfalso
          have ho2 := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₂
          have hz2_end : otherEnd G v z₂ = u := by rw [← he₂]; exact congrArg Prod.fst ho2
          have hz2_pr : otherPrev G v z₂ = y₂ := by rw [← he₂]; exact congrArg Prod.snd ho2
          have hback : otherDart G (otherEnd G v zv) (otherPrev G v zv) =
              otherDart G (otherEnd G v z₂) (otherPrev G v z₂) := by rw [h, hz2_end, h2, hz2_pr]
          rw [ho, otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hv)) hz₂_adj] at hback
          exact (Finset.mem_sdiff.mp hzv_mem).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Prod.snd hback))))
        · rw [← h3, ← h]; exact congrArg Prod.fst ho
      · exact hM.no_loop_thread (VB_subset_V3 G hv) hzv_adj h
    let fu := f ⟨otherEnd G u yu, hM.mem_sdiff_delSet_of_V3 hX
      ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hyu_adj).1) hyu_out⟩
    let fv := f ⟨otherEnd G v zv, hM.mem_sdiff_delSet_of_V3 hX
      ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hv)) hzv_adj).1) hzv_out⟩
    let Au := Finset.univ.filter (fun col => threadCompat (tLen G u yu) col fu)
    let Av := Finset.univ.filter (fun col => threadCompat (tLen G v zv) col fv)
    have hAu : 3 ≤ Au.card := by
      have hge1 := tLen_ne_zero_of_mem_VB hM hu hyu_adj
      have hle2 := hM.tLen_le_two (VB_subset_V3 G hu) hyu_adj
      have : tLen G u yu = 1 ∨ tLen G u yu = 2 := by omega
      rcases this with h1 | h2
      · simp only [Au, h1, threadCompat]
        have : ∀ a : Fin 5, 3 ≤ (Finset.univ.filter (fun col => ¬ (cycleGraph 5).Adj col a)).card := by decide
        exact this fu
      · simp only [Au, h2, threadCompat]
        have : ∀ a : Fin 5, 3 ≤ (Finset.univ.filter (fun col => col ≠ a)).card := by decide
        exact this fu
    have hAv : 3 ≤ Av.card := by
      have hge1 := tLen_ne_zero_of_mem_VB hM hv hzv_adj
      have hle2 := hM.tLen_le_two (VB_subset_V3 G hv) hzv_adj
      have : tLen G v zv = 1 ∨ tLen G v zv = 2 := by omega
      rcases this with h1 | h2
      · simp only [Av, h1, threadCompat]
        have : ∀ a : Fin 5, 3 ≤ (Finset.univ.filter (fun col => ¬ (cycleGraph 5).Adj col a)).card := by decide
        exact this fv
      · simp only [Av, h2, threadCompat]
        have : ∀ a : Fin 5, 3 ≤ (Finset.univ.filter (fun col => col ≠ a)).card := by decide
        exact this fv
    obtain ⟨cu, hcuA⟩ := Finset.card_pos.mp (by omega : 0 < Au.card)
    have hhit : 6 ≤ (nonAdjSet cu).card + Av.card := by rw [card_nonAdjSet]; omega
    obtain ⟨cv, hcvNA, hcvA⟩ := fin5_inter_nonempty hhit
    have hcu_ok : threadCompat (tLen G u yu) cu fu := (Finset.mem_filter.mp hcuA).2
    have hcv_ok : threadCompat (tLen G v zv) cv fv := (Finset.mem_filter.mp hcvA).2
    have hcuv : ¬ (cycleGraph 5).Adj cu cv := mem_nonAdjSet.mp hcvNA
    refine hM.no_extend_on_X hX f (fun x => if x = u then cu else cv) ?_ ?_
    · intro a ha y hay hend
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rcases hyu_all y hay with rfl | rfl | rfl
        · simp only [↓reduceIte, he₁, huv.symm, ht₁, threadCompat]; exact hcuv
        · simp only [↓reduceIte, he₂, huv.symm, ht₂, threadCompat]; exact hcuv
        · exact absurd hend hyu_out
      · rcases hzv_all y hay with rfl | rfl | rfl
        · have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₁
          have hz1e : otherEnd G a z₁ = u := by rw [← he₁]; exact congrArg Prod.fst ho
          have hz1t : tLen G a z₁ = 1 := by
            rw [← he₁, tLen_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₁, ht₁]
          simp only [huv.symm, ↓reduceIte, hz1e, hz1t, threadCompat]
          exact fun h => hcuv h.symm
        · have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₂
          have hz2e : otherEnd G a z₂ = u := by rw [← he₂]; exact congrArg Prod.fst ho
          have hz2t : tLen G a z₂ = 1 := by
            rw [← he₂, tLen_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₂, ht₂]
          simp only [huv.symm, ↓reduceIte, hz2e, hz2t, threadCompat]
          exact fun h => hcuv h.symm
        · exact absurd hend hzv_out
    · intro a ha y hay hout
      have ha' : a = u ∨ a = v := by simpa [X] using ha
      rcases ha' with rfl | rfl
      · rcases hyu_all y hay with rfl | rfl | rfl
        · exact absurd (by simp [X, he₁]) hout
        · exact absurd (by simp [X, he₂]) hout
        · simp only [↓reduceIte]; exact hcu_ok
      · rcases hzv_all y hay with rfl | rfl | rfl
        · have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₁
          have hz1e : otherEnd G a z₁ = u := by rw [← he₁]; exact congrArg Prod.fst ho
          exact absurd (by simp [X, hz1e]) hout
        · have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G hu)) hy₂
          have hz2e : otherEnd G a z₂ = u := by rw [← he₂]; exact congrArg Prod.fst ho
          exact absurd (by simp [X, hz2e]) hout
        · simp only [huv.symm, ↓reduceIte]; exact hcv_ok

/-- **Claim B1 (`graphB_isAcyclic`):** The Type-B `1`-thread graph `graphB G hM` is acyclic. -/
theorem graphB_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) :
    (graphB G hM).IsAcyclic := by
  let B := graphB G hM
  intro v₀ p₀ hp₀
  -- Pick a shortest cycle `p` in `B`!
  have hex : ∃ n, ∃ v : V, ∃ p : B.Walk v v, p.IsCycle ∧ p.length = n :=
    ⟨p₀.length, v₀, p₀, hp₀, rfl⟩
  set m := Nat.find hex
  obtain ⟨v, p, hp, hpm⟩ := Nat.find_spec hex
  change p.length = m at hpm
  have hmin : ∀ {w : V} (q : B.Walk w w), q.IsCycle → m ≤ q.length :=
    fun {w} q hq => Nat.find_min' hex ⟨w, q, hq, rfl⟩
  have hm3 : 3 ≤ m := by rw [← hpm]; exact hp.three_le_length
  have hm1 : 1 ≤ m := by omega
  -- Vertices along the cycle: u i = p.getVert i for i : Fin m
  let u : Fin m → V := fun i => p.getVert i.val
  have hu_in_sup : ∀ i : Fin m, u i ∈ p.support := fun i => Walk.getVert_mem_support p i.val
  have hu_VB : ∀ i : Fin m, u i ∈ VB G := by
    intro i
    have hadj : B.Adj (p.getVert i.val) (p.getVert (i.val + 1)) :=
      p.adj_getVert_succ (by omega)
    exact hadj.1
  have hu_inj : Function.Injective u := by
    intro a b hab
    -- Use hp.support_nodup (c.support.tail.Nodup)!
    have htail := hp.support_nodup
    have htail_len : p.support.tail.length = m := by
      rw [List.length_tail, Walk.length_support, hpm]; omega
    have hget : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m),
        p.support.tail[k - 1]'(by omega) = p.getVert k := by
      intro k hk1 hkm
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert p]
      congr 1; omega
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · exfalso
        have h0m : p.getVert 0 = p.getVert m := by rw [Walk.getVert_zero, ← hpm, Walk.getVert_length]
        have hEq : p.getVert m = p.getVert b.val := by
          rw [← h0m, ← ha0]; exact hab
        have hidx : (⟨m - 1, by omega⟩ : Fin p.support.tail.length) = ⟨b.val - 1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp htail)
            ((hget m (by omega) le_rfl).trans (hEq.trans (hget b.val (by omega) (by omega)).symm))
        have hv := congrArg Fin.val hidx; dsimp only at hv; omega
    · by_cases hb0 : b.val = 0
      · exfalso
        have h0m : p.getVert 0 = p.getVert m := by rw [Walk.getVert_zero, ← hpm, Walk.getVert_length]
        have hEq : p.getVert a.val = p.getVert m := by
          rw [← h0m, ← hb0]; exact hab
        have hidx : (⟨a.val - 1, by omega⟩ : Fin p.support.tail.length) = ⟨m - 1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp htail)
            ((hget a.val (by omega) (by omega)).trans (hEq.trans (hget m (by omega) le_rfl).symm))
        have hv := congrArg Fin.val hidx; dsimp only at hv; omega
      · have hidx : (⟨a.val - 1, by omega⟩ : Fin p.support.tail.length) = ⟨b.val - 1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp htail)
            ((hget a.val (by omega) (by omega)).trans (hab.trans (hget b.val (by omega) (by omega)).symm))
        have hv := congrArg Fin.val hidx; dsimp only at hv
        exact Fin.ext (by omega)
  let nextI : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm1⟩
  let prevI : Fin m → Fin m := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm1⟩
  have hprev_next : ∀ i : Fin m, prevI (nextI i) = i := fun i => by
    apply Fin.ext; dsimp only [prevI, nextI]
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + m - 1 = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have him : i.val = m - 1 := by omega
      rw [show i.val + 1 = m by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : m - 1 < m), him]
  have hnext_prev : ∀ i : Fin m, nextI (prevI i) = i := fun i => by
    apply Fin.ext; dsimp only [prevI, nextI]
    by_cases h0 : i.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < m), show i.val - 1 + 1 = i.val by omega,
        Nat.mod_eq_of_lt i.isLt]
  have hnext_ne_prev : ∀ i : Fin m, nextI i ≠ prevI i := by
    intro i h
    have hv := congrArg Fin.val h; dsimp only [nextI, prevI] at hv
    by_cases h0 : i.val = 0
    · rw [h0] at hv; simp [Nat.mod_eq_of_lt (by omega : 1 < m),
        Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv; omega
    · by_cases hm' : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hm', show i.val + m - 1 = (i.val - 1) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv; omega
      · have him : i.val = m - 1 := by omega
        rw [show i.val + 1 = m by omega, Nat.mod_self,
          show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv; omega
  have hu_adj_next : ∀ i : Fin m, B.Adj (u i) (u (nextI i)) := by
    intro i
    have h1 := p.adj_getVert_succ (by omega : i.val < p.length)
    by_cases h : i.val + 1 < m
    · simpa [u, nextI, Nat.mod_eq_of_lt h] using h1
    · have him : i.val = m - 1 := by omega
      have hmod : (i.val + 1) % m = 0 := by rw [show i.val + 1 = m by omega, Nat.mod_self]
      have hpend : p.getVert (i.val + 1) = p.getVert 0 := by
        rw [show i.val + 1 = p.length by omega, Walk.getVert_length, Walk.getVert_zero]
      simpa [u, nextI, hmod, hpend] using h1
  -- No B-chords! If B.Adj (u i) (u j), then j = nextI i or j = prevI i!
  have hno_chord : ∀ i j : Fin m, B.Adj (u i) (u j) → j = nextI i ∨ j = prevI i := by
    intro i j hij
    by_contra hnc
    push Not at hnc
    have hne_ij : i ≠ j := fun h => B.loopless.irrefl (u i) (h ▸ hij)
    -- Build the shorter cycle along the arc from i to j (or from j to i)!
    -- Let d = (j - i) mod m, 2 ≤ d ≤ m - 2. Take the shorter of d and m - d!
    -- Build walk of length d from u a to u b along nextI
    have build_arc : ∀ (a : Fin m) (d : ℕ), 2 ≤ d → d ≤ m - 2 →
        B.Adj (u a) (u ⟨(a.val + d) % m, Nat.mod_lt _ hm1⟩) → False := by
      intro a d hd2 hdm hadj_ab
      -- Walk w from u a to u (a + d mod m) of length d
      have hw_ex : ∀ (k : ℕ), k ≤ d →
          ∃ w : B.Walk (u a) (u ⟨(a.val + k) % m, Nat.mod_lt _ hm1⟩),
            w.length = k ∧
            w.support = (List.range (k + 1)).map (fun t => u ⟨(a.val + t) % m, Nat.mod_lt _ hm1⟩) := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨(Walk.nil : B.Walk (u a) (u a)).copy rfl (by congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]),
            by simp, by simp [Walk.support_copy, Nat.mod_eq_of_lt a.isLt]⟩
        | succ k ih =>
          obtain ⟨w, hwlen, hwsup⟩ := ih (by omega)
          let cur : Fin m := ⟨(a.val + k) % m, Nat.mod_lt _ hm1⟩
          have hnxt_eq : nextI cur = ⟨(a.val + (k + 1)) % m, Nat.mod_lt _ hm1⟩ := by
            apply Fin.ext; dsimp only [nextI, cur]
            rw [Nat.mod_add_mod, Nat.add_assoc]
          have hstep : B.Adj (u cur) (u ⟨(a.val + (k + 1)) % m, Nat.mod_lt _ hm1⟩) := by
            rw [← hnxt_eq]; exact hu_adj_next cur
          refine ⟨w.concat hstep, by simp [hwlen], ?_⟩
          rw [Walk.support_concat, hwsup, List.range_succ (n := k + 1), List.map_append, List.map_singleton]
      obtain ⟨w, hwlen, hwsup⟩ := hw_ex d le_rfl
      -- Close w with edge hadj_ab.symm to get a cycle of length d + 1 < m!
      let q : B.Walk (u a) (u a) := w.concat hadj_ab.symm
      have hqlen : q.length = d + 1 := by simp [q, hwlen]
      have hqsup : q.support = (List.range (d + 1)).map (fun t => u ⟨(a.val + t) % m, Nat.mod_lt _ hm1⟩) ++ [u a] := by
        rw [Walk.support_concat, hwsup]
      have hq_nodup : q.support.tail.Nodup := by
        have htail_eq : q.support.tail =
            ((List.range d).map (fun t => u ⟨(a.val + (t + 1)) % m, Nat.mod_lt _ hm1⟩)) ++ [u a] := by
          rw [hqsup, List.range_succ_eq_map, List.map_cons, List.cons_append, List.tail_cons,
            List.map_map, Function.comp_def]
        rw [htail_eq, List.nodup_append]
        refine ⟨?_, List.nodup_singleton _, ?_⟩
        · rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro t1 ht1 t2 ht2 heq
          have ht1' := List.mem_range.mp ht1
          have ht2' := List.mem_range.mp ht2
          have hmod := congrArg Fin.val (hu_inj heq); dsimp only at hmod
          have h1 := mod_add_left_cancel hmod
          rw [Nat.mod_eq_of_lt (by omega : t1 + 1 < m), Nat.mod_eq_of_lt (by omega : t2 + 1 < m)] at h1
          omega
        · intro x hx z hz
          rw [List.mem_singleton] at hz; subst hz
          intro hxz; subst hxz
          simp only [List.mem_map, List.mem_range] at hx
          obtain ⟨t, ht, heq⟩ := hx
          have hmod := congrArg Fin.val (hu_inj heq); dsimp only at hmod
          have h0 : (a.val + 0) % m = a.val := by simp [Nat.mod_eq_of_lt a.isLt]
          conv_rhs at hmod => rw [← h0]
          have h1 := mod_add_left_cancel hmod
          rw [Nat.mod_eq_of_lt (by omega : t + 1 < m), Nat.zero_mod] at h1
          omega
      have hq_ne : q ≠ Walk.nil := fun h => by rw [h] at hqlen; simp at hqlen
      have hq_trail : q.IsTrail := by
        -- Any closed walk of length ≥ 3 with support.tail.Nodup is a trail!
        have hedges_get : ∀ {x y : V} (r : B.Walk x y) (k : ℕ) (hk : k < r.length),
            r.edges[k]'(by rw [Walk.length_edges]; exact hk) = s(r.getVert k, r.getVert (k + 1)) := by
          intro x y r; induction r with
          | nil => intro k hk; simp at hk
          | cons _ _ ih => intro k hk; cases k with | zero => simp | succ k => simpa using ih k (by simpa using hk)
        rw [Walk.isTrail_def, List.nodup_iff_injective_getElem]
        intro x y hxy
        have hx_lt : x.val < q.length := Walk.length_edges q ▸ x.isLt
        have hy_lt : y.val < q.length := Walk.length_edges q ▸ y.isLt
        have hab' : s(q.getVert x.val, q.getVert (x.val + 1)) = s(q.getVert y.val, q.getVert (y.val + 1)) :=
          (hedges_get q x.val hx_lt).symm.trans (hxy.trans (hedges_get q y.val hy_lt))
        rw [Sym2.eq_iff] at hab'
        have htl : q.support.tail.length = q.length := by rw [List.length_tail, Walk.length_support]; omega
        have hgt : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ q.length),
            q.support.tail[k - 1]'(by omega) = q.getVert k := fun k hk1 hkl => by
          rw [List.getElem_tail, Walk.support_getElem_eq_getVert q]; congr 1; omega
        have hinj : ∀ k₁ k₂, 1 ≤ k₁ → k₁ ≤ q.length → 1 ≤ k₂ → k₂ ≤ q.length →
            q.getVert k₁ = q.getVert k₂ → k₁ = k₂ := fun k₁ k₂ h1 h1' h2 h2' heq => by
          have hidx : (⟨k₁ - 1, by omega⟩ : Fin q.support.tail.length) = ⟨k₂ - 1, by omega⟩ :=
            (List.nodup_iff_injective_getElem.mp hq_nodup)
              ((hgt k₁ h1 h1').trans (heq.trans (hgt k₂ h2 h2').symm))
          have hv := congrArg Fin.val hidx; dsimp only at hv; omega
        rcases hab' with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by have := hinj (x.val + 1) (y.val + 1) (by omega) (by omega) (by omega) (by omega) h2; omega)
        · exfalso
          by_cases hx0 : x.val = 0
          · have h0 : q.getVert 0 = q.getVert q.length := by simp
            rw [hx0, h0] at h1
            have hyl := (hinj q.length (y.val + 1) (by omega) le_rfl (by omega) (by omega) h1).symm
            have h2' : q.getVert 1 = q.getVert y.val := by simpa [hx0] using h2
            have hy1 := (hinj 1 y.val le_rfl (by omega) (by omega) (by omega) h2').symm
            omega
          · by_cases hy0 : y.val = 0
            · have h0 : q.getVert 0 = q.getVert q.length := by simp
              rw [hy0, h0] at h2
              have hxl := hinj (x.val + 1) q.length (by omega) (by omega) (by omega) le_rfl h2
              have h1' : q.getVert x.val = q.getVert 1 := by simpa [hy0] using h1
              have hx1 := hinj x.val 1 (by omega) (by omega) le_rfl (by omega) h1'
              omega
            · have h1' := hinj x.val (y.val + 1) (by omega) (by omega) (by omega) (by omega) h1
              have h2' := hinj (x.val + 1) y.val (by omega) (by omega) (by omega) (by omega) h2
              omega
      have hq_cyc : q.IsCycle := by rw [Walk.isCycle_def]; exact ⟨hq_trail, hq_ne, hq_nodup⟩
      have := hmin q hq_cyc
      omega
    let d := (j.val + m - i.val) % m
    have hd_lt : d < m := Nat.mod_lt _ hm1
    have hd_eq : (i.val + d) % m = j.val := by
      dsimp only [d]
      by_cases hle : i.val ≤ j.val
      · have heq : j.val + m - i.val = (j.val - i.val) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - i.val < m),
          show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      · rw [Nat.mod_eq_of_lt (by omega : j.val + m - i.val < m),
          show i.val + (j.val + m - i.val) = j.val + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
    have hd0 : d ≠ 0 := by
      intro h; rw [h, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at hd_eq
      exact hne_ij (Fin.ext hd_eq)
    have hd1 : d ≠ 1 := by
      intro h; apply hnc.1; apply Fin.ext; dsimp only [nextI]; rw [← hd_eq, h]
    have hdm1 : d ≠ m - 1 := by
      intro h; apply hnc.2; apply Fin.ext; dsimp only [prevI]
      rw [← hd_eq, h]; congr 1; omega
    exact build_arc i d (by omega) (by omega) (by convert hij using 2; exact Fin.ext hd_eq)
  -- Now delete X = Finset.univ.image u ⊆ VB G ⊆ V3 G!
  let X : Finset V := Finset.univ.image u
  have hX : X ⊆ V3 G := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact VB_subset_V3 G (hu_VB i)
  obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨u ⟨0, hm1⟩, Finset.mem_image.mpr ⟨⟨0, hm1⟩, Finset.mem_univ _, rfl⟩⟩
  -- For each i : Fin m, identify the two cycle 1-thread darts yNext i, yPrev i and the unique 3rd dart y3 i!
  have hdart_next : ∀ i : Fin m, ∃ y, G.Adj (u i) y ∧ tLen G (u i) y = 1 ∧ otherEnd G (u i) y = u (nextI i) :=
    fun i => (hu_adj_next i).2.2
  have hdart_prev : ∀ i : Fin m, ∃ y, G.Adj (u i) y ∧ tLen G (u i) y = 1 ∧ otherEnd G (u i) y = u (prevI i) := by
    intro i
    have h := (hu_adj_next (prevI i)).symm
    rw [hnext_prev i] at h
    exact h.2.2
  choose yN hyN_adj hyN_t hyN_end using hdart_next
  choose yP hyP_adj hyP_t hyP_end using hdart_prev
  have hyNP_ne : ∀ i : Fin m, yN i ≠ yP i := fun i h => by
    have : u (nextI i) = u (prevI i) := by rw [← hyN_end i, ← hyP_end i, h]
    exact hnext_ne_prev i (hu_inj this)
  have h3rd : ∀ i : Fin m, ∃ y3, G.Adj (u i) y3 ∧ y3 ≠ yN i ∧ y3 ≠ yP i ∧
      ∀ y, G.Adj (u i) y → y = yN i ∨ y = yP i ∨ y = y3 := by
    intro i
    have hdeg : G.degree (u i) = 3 := by rcases (mem_VB G).mp (hu_VB i) with h | h <;> exact h.1
    have hcard : ((G.neighborFinset (u i)) \ {yN i, yP i}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr (hyN_adj i)
        · exact (G.mem_neighborFinset _ _).mpr (hyP_adj i)),
        G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair (hyNP_ne i)]
    obtain ⟨y3, hy3⟩ := Finset.card_eq_one.mp hcard
    have hmem : y3 ∈ (G.neighborFinset (u i)) \ {yN i, yP i} := by rw [hy3]; simp
    obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    refine ⟨y3, (G.mem_neighborFinset _ _).mp hnb, hnot.1, hnot.2, fun y hy => ?_⟩
    by_cases h12 : y ∈ ({yN i, yP i} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h12
      rcases h12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have : y ∈ (G.neighborFinset (u i)) \ {yN i, yP i} :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hy, h12⟩
      rw [hy3, Finset.mem_singleton] at this
      exact Or.inr (Or.inr this)
  choose y3 hy3_adj hy3_neN hy3_neP hy3_all using h3rd
  -- If otherEnd G (u i) (y3 i) ∈ X, then y3 i MUST be a 2-thread chord!
  have hy3_inX_t2 : ∀ i : Fin m, otherEnd G (u i) (y3 i) ∈ X → tLen G (u i) (y3 i) = 2 := by
    intro i hin
    have hge1 := tLen_ne_zero_of_mem_VB hM (hu_VB i) (hy3_adj i)
    have hle2 := hM.tLen_le_two (VB_subset_V3 G (hu_VB i)) (hy3_adj i)
    by_contra hne2
    have ht1 : tLen G (u i) (y3 i) = 1 := by omega
    obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hin
    have hadj : B.Adj (u i) (u j) := ⟨hu_VB i, hu_VB j, y3 i, hy3_adj i, ht1, hjeq.symm⟩
    rcases hno_chord i j hadj with rfl | rfl
    · exact no_parallel_1threads_VB hM (hu_VB i) (hu_VB (nextI i)) (hy3_adj i) (hyN_adj i)
        (hy3_neN i) ht1 (hyN_t i) hjeq.symm (hyN_end i)
    · exact no_parallel_1threads_VB hM (hu_VB i) (hu_VB (prevI i)) (hy3_adj i) (hyP_adj i)
        (hy3_neP i) ht1 (hyP_t i) hjeq.symm (hyP_end i)
  -- Set M of indices whose 3rd dart is a 2-thread chord inside X!
  let M : Finset (Fin m) := Finset.univ.filter (fun i => otherEnd G (u i) (y3 i) ∈ X)
  have hpartner : ∀ i ∈ M, ∃ j ∈ M, j ≠ i ∧ otherEnd G (u i) (y3 i) = u j ∧ otherEnd G (u j) (y3 j) = u i := by
    intro i hiM
    have hin : otherEnd G (u i) (y3 i) ∈ X := (Finset.mem_filter.mp hiM).2
    have ht2 : tLen G (u i) (y3 i) = 2 := hy3_inX_t2 i hin
    obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hin
    have hji : j ≠ i := fun h => hM.no_loop_thread (VB_subset_V3 G (hu_VB i)) (hy3_adj i) (h ▸ hjeq.symm)
    have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hu_VB i))) (hy3_adj i)
    have hpr_adj : G.Adj (u j) (otherPrev G (u i) (y3 i)) := by rw [hjeq]; exact otherDart_adj G (hy3_adj i)
    have hpr_t2 : tLen G (u j) (otherPrev G (u i) (y3 i)) = 2 := by
      rw [hjeq, tLen_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hu_VB i))) (hy3_adj i), ht2]
    have hpr_eq : otherPrev G (u i) (y3 i) = y3 j := by
      rcases hy3_all j _ hpr_adj with h | h | h
      · rw [h, hyN_t j] at hpr_t2; omega
      · rw [h, hyP_t j] at hpr_t2; omega
      · exact h
    have hj_end : otherEnd G (u j) (y3 j) = u i := by
      rw [← hpr_eq, hjeq]; exact congrArg Prod.fst ho
    have hjM : j ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      rw [hj_end]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    exact ⟨j, hjM, hji, hjeq.symm, hj_end⟩
  -- Helper: given a colouring `col : Fin m → Fin 5` satisfying cycle non-adj, 2-thread chords,
  -- and external 3rd darts, derive False via `no_extend_on_X`!
  have hfinish : ∀ col : Fin m → Fin 5,
      (∀ i : Fin m, ¬ (cycleGraph 5).Adj (col i) (col (nextI i))) →
      (∀ i ∈ M, ∀ j : Fin m, otherEnd G (u i) (y3 i) = u j → col i ≠ col j) →
      (∀ i : Fin m, ∀ hout : otherEnd G (u i) (y3 i) ∉ X,
        threadCompat (tLen G (u i) (y3 i)) (col i)
          (f ⟨otherEnd G (u i) (y3 i), hM.mem_sdiff_delSet_of_V3 hX
            ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hu_VB i))) (hy3_adj i)).1) hout⟩)) →
      False := by
    intro col hcyc hch hext
    let cX : V → Fin 5 := fun x =>
      if hx : x ∈ X then col (Finset.mem_image.mp hx).choose else 0
    have hcX_u : ∀ i : Fin m, cX (u i) = col i := fun i => by
      have hiX : u i ∈ X := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simp only [cX, hiX, ↓reduceDIte]
      exact congrArg col (hu_inj (Finset.mem_image.mp hiX).choose_spec.2)
    refine hM.no_extend_on_X hX f cX ?_ ?_
    · intro a ha y hay hend
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [hcX_u i]
      rcases hy3_all i y hay with rfl | rfl | rfl
      · rw [hyN_end i, hcX_u (nextI i), hyN_t i]; exact hcyc i
      · rw [hyP_end i, hcX_u (prevI i), hyP_t i]
        have h := hcyc (prevI i)
        rw [hnext_prev i] at h
        exact fun hba => h hba.symm
      · have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hend⟩
        obtain ⟨j, _, _, hjend, _⟩ := hpartner i hiM
        rw [hjend, hcX_u j, hy3_inX_t2 i hend]
        exact hch i hiM j hjend
    · intro a ha y hay hout
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [hcX_u i]
      rcases hy3_all i y hay with rfl | rfl | rfl
      · exact absurd (by rw [hyN_end i]; exact Finset.mem_image.mpr ⟨nextI i, Finset.mem_univ _, rfl⟩) hout
      · exact absurd (by rw [hyP_end i]; exact Finset.mem_image.mpr ⟨prevI i, Finset.mem_univ _, rfl⟩) hout
      · exact hext i hout
  -- Split: M = Finset.univ vs M ≠ Finset.univ!
  by_cases hallM : M = Finset.univ
  · -- Case 1: Every vertex has a 2-thread chord inside X! Colour partner pairs {0, 2}!
    let partner : Fin m → Fin m := fun i =>
      (hpartner i (hallM.symm ▸ Finset.mem_univ i)).choose
    have hp_spec : ∀ i : Fin m, partner i ≠ i ∧ otherEnd G (u i) (y3 i) = u (partner i) ∧
        otherEnd G (u (partner i)) (y3 (partner i)) = u i := fun i =>
      (hpartner i (hallM.symm ▸ Finset.mem_univ i)).choose_spec.2
    have hp_inv : ∀ i : Fin m, partner (partner i) = i := fun i => by
      have h1 := (hp_spec (partner i)).2.1
      have h2 := (hp_spec i).2.2
      exact hu_inj (h1.symm.trans h2)
    let col : Fin m → Fin 5 := fun i => if i.val < (partner i).val then 0 else 2
    refine hfinish col ?_ ?_ ?_
    · intro i
      dsimp only [col]
      split_ifs <;> decide
    · intro i _ j hj
      have hj_eq : j = partner i := hu_inj (hj.symm.trans (hp_spec i).2.1)
      subst hj_eq
      have hne := (hp_spec i).1
      have hval_ne : i.val ≠ (partner i).val := fun h => hne (Fin.ext h.symm)
      dsimp only [col]
      rw [hp_inv i]
      split_ifs with h1 h2
      · omega
      · decide
      · decide
      · omega
    · intro i hout
      have hiM : i ∈ M := by rw [hallM]; exact Finset.mem_univ i
      exact absurd (Finset.mem_filter.mp hiM).2 hout
  · -- Case 2: Some index `j₀ ∉ M`! Rotate indices so `0 ∉ M`!
    have hK_ne : (Finset.univ \ M).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h; apply hallM
      ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hi; exact (Finset.eq_empty_iff_forall_notMem.mp h) i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
    obtain ⟨j₀, hj₀⟩ := hK_ne
    have hj₀_notM : j₀ ∉ M := (Finset.mem_sdiff.mp hj₀).2
    -- Shifted indexing: rot t = (j₀ + t) % m for t : Fin m!
    let rot : Fin m → Fin m := fun t => ⟨(j₀.val + t.val) % m, Nat.mod_lt _ hm1⟩
    let unrot : Fin m → Fin m := fun i => ⟨(i.val + m - j₀.val) % m, Nat.mod_lt _ hm1⟩
    have hrot_unrot : ∀ i : Fin m, rot (unrot i) = i := fun i => by
      apply Fin.ext; dsimp only [rot, unrot]
      by_cases hle : j₀.val ≤ i.val
      · rw [show i.val + m - j₀.val = (i.val - j₀.val) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.val - j₀.val < m),
          show j₀.val + (i.val - j₀.val) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      · rw [Nat.mod_eq_of_lt (by omega : i.val + m - j₀.val < m),
          show j₀.val + (i.val + m - j₀.val) = i.val + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt]
    have hunrot_rot : ∀ t : Fin m, unrot (rot t) = t := fun t => by
      apply Fin.ext; dsimp only [rot, unrot]
      have h1 : (j₀.val + t.val) % m + m - j₀.val =
          ((j₀.val + t.val) % m + (m - j₀.val)) := by omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j₀.val + t.val + (m - j₀.val) = t.val + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt t.isLt]
    have hrot_next : ∀ t : Fin m, rot (nextI t) = nextI (rot t) := fun t => by
      apply Fin.ext; dsimp only [rot, nextI]
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    have hrot0 : rot ⟨0, hm1⟩ = j₀ := Fin.ext (by simp [rot, Nat.mod_eq_of_lt j₀.isLt])
    -- Set K of rotated indices t with rot t ∉ M (contains 0!)
    let K : Finset (Fin m) := Finset.univ.filter (fun t => rot t ∉ M)
    have h0K : (⟨0, hm1⟩ : Fin m) ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hrot0]⟩
    -- Sort K into a strictly increasing list via `(List.finRange m).filter (· ∈ K)`!
    let Ks : List (Fin m) := (List.finRange m).filter (fun t => decide (t ∈ K))
    have hKs_mem : ∀ t : Fin m, t ∈ Ks ↔ t ∈ K := fun t => by
      simp [Ks]
    have hKs_len_pos : 1 ≤ Ks.length := by
      have : (⟨0, hm1⟩ : Fin m) ∈ Ks := (hKs_mem _).mpr h0K
      exact List.length_pos_of_mem this
    let k := Ks.length
    have hk1 : 1 ≤ k := hKs_len_pos
    have hKs_sorted : Ks.Pairwise (· < ·) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa [Fin.lt_def] using hij
    have hKs_zero : Ks[0]'(by omega) = ⟨0, hm1⟩ := by
      by_contra hne
      have h0in : (⟨0, hm1⟩ : Fin m) ∈ Ks := (hKs_mem _).mpr h0K
      obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp h0in
      have hidx_pos : 0 < idx := by
        by_contra h0
        have : idx = 0 := by omega
        subst this
        exact hne hval
      have hlt := List.pairwise_iff_getElem.mp hKs_sorted 0 idx (by omega) hidx hidx_pos
      rw [hval] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    -- External lists L : Fin k → Finset (Fin 5) of size ≥ 3!
    let L : Fin k → Finset (Fin 5) := fun r =>
      let i := rot (Ks[r.val]'r.isLt)
      if hout : otherEnd G (u i) (y3 i) ∉ X then
        Finset.univ.filter (fun col => threadCompat (tLen G (u i) (y3 i)) col
          (f ⟨otherEnd G (u i) (y3 i), hM.mem_sdiff_delSet_of_V3 hX
            ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hu_VB i))) (hy3_adj i)).1) hout⟩))
      else Finset.univ
    have hL_card : ∀ r : Fin k, 3 ≤ (L r).card := fun r => by
      set i := rot (Ks[r.val]'r.isLt)
      by_cases hout : otherEnd G (u i) (y3 i) ∉ X
      · have hL_eq : L r = Finset.univ.filter (fun col => threadCompat (tLen G (u i) (y3 i)) col
            (f ⟨otherEnd G (u i) (y3 i), hM.mem_sdiff_delSet_of_V3 hX
              ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hu_VB i))) (hy3_adj i)).1) hout⟩)) := by
          dsimp only [L]
          exact dite_eq_left hout
        rw [hL_eq]
        have hge1 := tLen_ne_zero_of_mem_VB hM (hu_VB i) (hy3_adj i)
        have hle2 := hM.tLen_le_two (VB_subset_V3 G (hu_VB i)) (hy3_adj i)
        have : tLen G (u i) (y3 i) = 1 ∨ tLen G (u i) (y3 i) = 2 := by omega
        rcases this with h1 | h2
        · set a := f ⟨otherEnd G (u i) (y3 i), hM.mem_sdiff_delSet_of_V3 hX
            ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hu_VB i))) (hy3_adj i)).1) hout⟩
          have heq : Finset.univ.filter (fun col => threadCompat (tLen G (u i) (y3 i)) col a) = nonAdjSet a := by
            ext col
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, threadCompat, mem_nonAdjSet]
            exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
          rw [heq, card_nonAdjSet]
        · set a := f ⟨otherEnd G (u i) (y3 i), hM.mem_sdiff_delSet_of_V3 hX
            ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hu_VB i))) (hy3_adj i)).1) hout⟩
          have heq : Finset.univ.filter (fun col => threadCompat (tLen G (u i) (y3 i)) col a) = Finset.univ.erase a := by
            ext col
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2, threadCompat, Finset.mem_erase, and_true]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          omega
      · have hL_eq : L r = Finset.univ := by
          dsimp only [L]
          exact dite_eq_right hout
        rw [hL_eq, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨cK, hcKL, hcKadj⟩ := cycle_nonAdj_colorable hk1 L hL_card
    -- Map each t ∈ K to its colour in cK, and for ANY t : Fin m define nextAnchor t ∈ Fin k!
    have hidxK : ∀ t ∈ K, ∃ r : Fin k, Ks[r.val]'r.isLt = t := fun t ht => by
      obtain ⟨r, hr, hval⟩ := List.mem_iff_getElem.mp ((hKs_mem t).mpr ht)
      exact ⟨⟨r, hr⟩, hval⟩
    -- For any n : ℕ (with n < m), define anchorIdx n = first r : Fin k with n < Ks[r], else 0!
    -- Wait: even simpler! Track for each n : ℕ (0 ≤ n < m) the last index r ∈ Fin k with Ks[r] ≤ n!
    let prevR : ∀ n : ℕ, n < m → Fin k := fun n _ =>
      let S := (Finset.univ : Finset (Fin k)).filter (fun r => (Ks[r.val]'r.isLt).val ≤ n)
      have hS_ne : S.Nonempty := ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hKs_zero]; simp⟩⟩
      S.max' hS_ne
    let nextR : ∀ n : ℕ, n < m → Fin k := fun n hn =>
      ⟨((prevR n hn).val + 1) % k, Nat.mod_lt _ hk1⟩
    have hprevR_le : ∀ (n : ℕ) (hn : n < m), (Ks[(prevR n hn).val]'(prevR n hn).isLt).val ≤ n := fun n hn => by
      let S := (Finset.univ : Finset (Fin k)).filter (fun r => (Ks[r.val]'r.isLt).val ≤ n)
      have hS_ne : S.Nonempty := ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hKs_zero]; simp⟩⟩
      exact (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hprevR_max : ∀ (n : ℕ) (hn : n < m) (r : Fin k),
        (Ks[r.val]'r.isLt).val ≤ n → r ≤ prevR n hn := fun n hn r hr =>
      Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
    -- Key step relations for prevR and nextR when advancing from n to n + 1!
    have hprevR_eq_of_mem : ∀ (n : ℕ) (hn : n < m) (r : Fin k),
        Ks[r.val]'r.isLt = ⟨n, hn⟩ → prevR n hn = r := by
      intro n hn r hr
      apply le_antisymm
      · by_contra hgt
        have hlt_r : r.val < (prevR n hn).val := by
          have : r < prevR n hn := lt_of_not_ge hgt; exact this
        have hlt_val : (Ks[r.val]'r.isLt).val < (Ks[(prevR n hn).val]'(prevR n hn).isLt).val :=
          Fin.lt_def.mp (List.pairwise_iff_getElem.mp hKs_sorted r.val (prevR n hn).val
            r.isLt (prevR n hn).isLt hlt_r)
        have hle := hprevR_le n hn
        have : (Ks[r.val]'r.isLt).val = n := congrArg Fin.val hr
        omega
      · exact hprevR_max n hn r (by rw [hr])
    have hprevR_succ_notK : ∀ (n : ℕ) (hn : n + 1 < m), (⟨n + 1, hn⟩ : Fin m) ∉ K →
        prevR (n + 1) hn = prevR n (by omega) := by
      intro n hn hnotK
      apply le_antisymm
      · apply hprevR_max n (by omega) (prevR (n + 1) hn)
        have hle := hprevR_le (n + 1) hn
        have hne : (Ks[(prevR (n + 1) hn).val]'(prevR (n + 1) hn).isLt).val ≠ n + 1 := by
          intro heq
          apply hnotK
          have hmem : Ks[(prevR (n + 1) hn).val]'(prevR (n + 1) hn).isLt ∈ Ks := List.getElem_mem _
          rw [hKs_mem] at hmem
          convert hmem using 1
          exact Fin.ext heq.symm
        omega
      · exact hprevR_max (n + 1) hn (prevR n (by omega)) (by have := hprevR_le n (by omega); omega)
    have hprevR_succ_memK : ∀ (n : ℕ) (hn : n + 1 < m) (r : Fin k),
        Ks[r.val]'r.isLt = ⟨n + 1, hn⟩ → nextR n (by omega) = r := by
      intro n hn r hr
      -- r must equal prevR n + 1!
      have hlt_r : (prevR n (by omega)).val < r.val := by
        by_contra hge
        have hle_val : (Ks[r.val]'r.isLt).val ≤ (Ks[(prevR n (by omega)).val]'(prevR n (by omega)).isLt).val := by
          by_cases heq : r.val = (prevR n (by omega)).val
          · simp [heq]
          · exact le_of_lt (List.pairwise_iff_getElem.mp hKs_sorted r.val (prevR n (by omega)).val
              r.isLt (prevR n (by omega)).isLt (by omega))
        have hle_n := hprevR_le n (by omega)
        have : (Ks[r.val]'r.isLt).val = n + 1 := congrArg Fin.val hr
        omega
      have hsucc : (prevR n (by omega)).val + 1 = r.val := by
        by_contra hne
        let q : Fin k := ⟨(prevR n (by omega)).val + 1, by omega⟩
        have hq_lt_r : q.val < r.val := by dsimp [q]; omega
        have hq_val_lt : (Ks[q.val]'q.isLt).val < (Ks[r.val]'r.isLt).val :=
          List.pairwise_iff_getElem.mp hKs_sorted q.val r.val q.isLt r.isLt hq_lt_r
        have : (Ks[r.val]'r.isLt).val = n + 1 := congrArg Fin.val hr
        have hq_le : q ≤ prevR n (by omega) := hprevR_max n (by omega) q (by omega)
        exact absurd hq_le (by show ¬ ((prevR n (by omega)).val + 1 ≤ (prevR n (by omega)).val); omega)
      apply Fin.ext; dsimp only [nextR]; rw [hsucc, Nat.mod_eq_of_lt r.isLt]
    -- Partner function on rotated M-indices!
    have hrot_partner : ∀ t : Fin m, t ∉ K → ∃ s : Fin m, s ∉ K ∧ s ≠ t ∧
        otherEnd G (u (rot t)) (y3 (rot t)) = u (rot s) := by
      intro t ht
      have htM : rot t ∈ M := by
        by_contra h; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
      obtain ⟨j, hjM, hji, hjend, _⟩ := hpartner (rot t) htM
      refine ⟨unrot j, ?_, ?_, ?_⟩
      · intro hK; exact (Finset.mem_filter.mp hK).2 (by rwa [hrot_unrot j])
      · intro heq; apply hji; rw [← hrot_unrot j, heq]
      · rwa [hrot_unrot j]
    -- Build the prefix colouring inductively for t = 0, 1, ..., n (n < m)!
    have hbuild : ∀ (n : ℕ) (hn : n < m),
        ∃ g : Fin m → Fin 5,
          (∀ (r : Fin k), (Ks[r.val]'r.isLt).val ≤ n → g (Ks[r.val]'r.isLt) = cK r) ∧
          (∀ (t : ℕ) (ht : t < n), ¬ (cycleGraph 5).Adj (g ⟨t, by omega⟩) (g ⟨t + 1, by omega⟩)) ∧
          ¬ (cycleGraph 5).Adj (g ⟨n, hn⟩) (cK (nextR n hn)) ∧
          (∀ (t₁ t₂ : Fin m), t₁.val ≤ n → t₂.val ≤ n → t₁ ∉ K →
            otherEnd G (u (rot t₁)) (y3 (rot t₁)) = u (rot t₂) → g t₁ ≠ g t₂) := by
      intro n hn
      induction n with
      | zero =>
        refine ⟨fun _ => cK ⟨0, hk1⟩, ?_, fun _ ht => by omega, ?_, ?_⟩
        · intro r hr
          have hr0 : r = ⟨0, hk1⟩ := by
            have h0 := hprevR_eq_of_mem 0 hn ⟨0, hk1⟩ hKs_zero
            have hle := hprevR_max 0 hn r hr
            rw [h0] at hle
            exact Fin.ext (Nat.le_zero.mp hle)
          rw [hr0]
        · have h0 := hprevR_eq_of_mem 0 hn ⟨0, hk1⟩ hKs_zero
          have h := hcKadj ⟨0, hk1⟩
          convert h using 2
          dsimp only [nextR]; rw [h0]
        · intro t₁ _ ht1 _ hnotK
          have : t₁ = ⟨0, hm1⟩ := Fin.ext (Nat.le_zero.mp ht1)
          subst this; exact absurd h0K hnotK
      | succ n ih =>
        obtain ⟨g, hgK, hg_adj, hg_anc, hg_ch⟩ := ih (by omega)
        by_cases hmemK : (⟨n + 1, hn⟩ : Fin m) ∈ K
        · obtain ⟨r, hr⟩ := hidxK ⟨n + 1, hn⟩ hmemK
          have hnr : nextR n (by omega) = r := hprevR_succ_memK n hn r hr
          have hpr : prevR (n + 1) hn = r := hprevR_eq_of_mem (n + 1) hn r hr
          let g' : Fin m → Fin 5 := fun t => if t = ⟨n + 1, hn⟩ then cK r else g t
          refine ⟨g', ?_, ?_, ?_, ?_⟩
          · intro r' hr'
            by_cases heq : (Ks[r'.val]'r'.isLt).val = n + 1
            · have hr'eq : Ks[r'.val]'r'.isLt = ⟨n + 1, hn⟩ := Fin.ext heq
              have hrr' : r' = r := by
                have h1 := hprevR_eq_of_mem (n + 1) hn r' hr'eq
                rw [hpr] at h1; exact h1.symm
              simp only [g', hr'eq, ↓reduceIte]
              rw [hrr']
            · have hne : Ks[r'.val]'r'.isLt ≠ ⟨n + 1, hn⟩ := fun h => heq (congrArg Fin.val h)
              simp only [g', hne, ↓reduceIte]
              exact hgK r' (by omega)
          · intro t ht
            by_cases htn : t = n
            · subst htn
              have hne : (⟨t, by omega⟩ : Fin m) ≠ ⟨t + 1, hn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp only [g', hne, ↓reduceIte]
              rwa [← hnr]
            · have hne1 : (⟨t, by omega⟩ : Fin m) ≠ ⟨n + 1, hn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : (⟨t + 1, by omega⟩ : Fin m) ≠ ⟨n + 1, hn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp only [g', hne1, hne2, ↓reduceIte]
              exact hg_adj t (by omega)
          · simp only [g', ↓reduceIte]
            have h := hcKadj r
            convert h using 2
            dsimp only [nextR]; rw [hpr]
          · intro t₁ t₂ ht1 ht2 ht1notK hend
            have h1ne : t₁ ≠ ⟨n + 1, hn⟩ := fun h => ht1notK (h ▸ hmemK)
            have h2ne : t₂ ≠ ⟨n + 1, hn⟩ := by
              intro h; subst h
              obtain ⟨s, hsnotK, _, hsend⟩ := hrot_partner t₁ ht1notK
              have hs_eq : s = ⟨n + 1, hn⟩ := by
                have hrot_eq : rot s = rot ⟨n + 1, hn⟩ := hu_inj (hsend.symm.trans hend)
                rw [← hunrot_rot s, hrot_eq, hunrot_rot]
              exact hsnotK (hs_eq ▸ hmemK)
            have ht1' : t₁.val ≤ n := by have : t₁.val ≠ n + 1 := fun h => h1ne (Fin.ext h); omega
            have ht2' : t₂.val ≤ n := by have : t₂.val ≠ n + 1 := fun h => h2ne (Fin.ext h); omega
            simp only [g', h1ne, h2ne, ↓reduceIte]
            exact hg_ch t₁ t₂ ht1' ht2' ht1notK hend
        · -- ⟨n + 1, hn⟩ ∉ K! Pick col ∈ (nonAdjSet (g n) ∩ nonAdjSet (cK (nextR n))) avoiding partner if < n + 1!
          obtain ⟨s, hsnotK, hsne, hsend⟩ := hrot_partner ⟨n + 1, hn⟩ hmemK
          have h2card : 2 ≤ (nonAdjSet (g ⟨n, by omega⟩) ∩ nonAdjSet (cK (nextR n (by omega)))).card :=
            card_inter_nonAdj_ge_two hg_anc
          have h1card : 1 ≤ ((nonAdjSet (g ⟨n, by omega⟩) ∩ nonAdjSet (cK (nextR n (by omega)))).erase (g s)).card := by
            have := card_erase_ge (A := nonAdjSet (g ⟨n, by omega⟩) ∩ nonAdjSet (cK (nextR n (by omega)))) (g s)
            omega
          obtain ⟨col, hcol⟩ := Finset.card_pos.mp h1card
          obtain ⟨hcol_nes, hcol_in⟩ := Finset.mem_erase.mp hcol
          obtain ⟨hcol_prev, hcol_anc⟩ := Finset.mem_inter.mp hcol_in
          rw [mem_nonAdjSet] at hcol_prev hcol_anc
          have hnext_eq : nextR (n + 1) hn = nextR n (by omega) := by
            dsimp only [nextR]; rw [hprevR_succ_notK n hn hmemK]
          let g' : Fin m → Fin 5 := fun t => if t = ⟨n + 1, hn⟩ then col else g t
          refine ⟨g', ?_, ?_, ?_, ?_⟩
          · intro r hr
            have hne : Ks[r.val]'r.isLt ≠ ⟨n + 1, hn⟩ := fun h =>
              hmemK (h ▸ (hKs_mem _).mp (List.getElem_mem _))
            have hlt : (Ks[r.val]'r.isLt).val ≤ n := by
              have : (Ks[r.val]'r.isLt).val ≠ n + 1 := fun h => hne (Fin.ext h); omega
            simp only [g', hne, ↓reduceIte]
            exact hgK r hlt
          · intro t ht
            by_cases htn : t = n
            · subst htn
              have hne : (⟨t, by omega⟩ : Fin m) ≠ ⟨t + 1, hn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp only [g', hne, ↓reduceIte]
              exact hcol_prev
            · have hne1 : (⟨t, by omega⟩ : Fin m) ≠ ⟨n + 1, hn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : (⟨t + 1, by omega⟩ : Fin m) ≠ ⟨n + 1, hn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp only [g', hne1, hne2, ↓reduceIte]
              exact hg_adj t (by omega)
          · simp only [g', ↓reduceIte, hnext_eq]
            exact fun h => hcol_anc h.symm
          · intro t₁ t₂ ht1 ht2 ht1notK hend
            by_cases h1eq : t₁ = ⟨n + 1, hn⟩
            · subst h1eq
              have ht2_eq : t₂ = s := by
                have hrot_eq : rot t₂ = rot s := hu_inj (hend.symm.trans hsend)
                rw [← hunrot_rot t₂, hrot_eq, hunrot_rot]
              subst ht2_eq
              simp only [g', ↓reduceIte, hsne]
              exact hcol_nes
            · by_cases h2eq : t₂ = ⟨n + 1, hn⟩
              · subst h2eq
                -- Then t₁ is the partner of ⟨n + 1, hn⟩, so t₁ = s!
                have ht1M : rot t₁ ∈ M := by
                  by_contra h; exact ht1notK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                obtain ⟨j, _, _, hjend, hjback⟩ := hpartner (rot t₁) ht1M
                have hjeq : j = rot ⟨n + 1, hn⟩ := hu_inj (hjend.symm.trans hend)
                rw [hjeq] at hjback
                have ht1_eq : t₁ = s := by
                  have hrot_eq : rot t₁ = rot s := hu_inj (hjback.symm.trans hsend)
                  rw [← hunrot_rot t₁, hrot_eq, hunrot_rot]
                subst ht1_eq
                simp only [g', hsne, ↓reduceIte]
                exact hcol_nes.symm
              · have ht1' : t₁.val ≤ n := by have : t₁.val ≠ n + 1 := fun h => h1eq (Fin.ext h); omega
                have ht2' : t₂.val ≤ n := by have : t₂.val ≠ n + 1 := fun h => h2eq (Fin.ext h); omega
                simp only [g', h1eq, h2eq, ↓reduceIte]
                exact hg_ch t₁ t₂ ht1' ht2' ht1notK hend
    obtain ⟨g, hgK, hg_adj, hg_anc, hg_ch⟩ := hbuild (m - 1) (by omega)
    -- At n = m - 1, prevR (m - 1) = k - 1 so nextR (m - 1) = 0, giving ¬ Adj (g (m - 1)) (g 0)!
    have hprev_last : prevR (m - 1) (by omega) = ⟨k - 1, by omega⟩ := by
      apply le_antisymm
      · exact Fin.mk_le_mk.mpr (by have := (prevR (m - 1) (by omega)).isLt; omega)
      · exact hprevR_max (m - 1) (by omega) ⟨k - 1, by omega⟩
          (by have := (Ks[k - 1]'(by omega)).isLt; omega)
    have hnext_last : nextR (m - 1) (by omega) = ⟨0, hk1⟩ := by
      apply Fin.ext; dsimp only [nextR]; rw [hprev_last]; dsimp only
      rw [show k - 1 + 1 = k by omega, Nat.mod_self]
    have hg0 : g ⟨0, hm1⟩ = cK ⟨0, hk1⟩ := by
      have h := hgK ⟨0, hk1⟩ (by rw [hKs_zero]; simp)
      rwa [hKs_zero] at h
    -- Unrotate `g` back to `col i = g (unrot i)`!
    refine hfinish (fun i => g (unrot i)) ?_ ?_ ?_
    · intro i
      set t := unrot i
      have hni : unrot (nextI i) = nextI t := by
        rw [← hunrot_rot (nextI t), hrot_next t, show rot t = i from hrot_unrot i]
      rw [hni]
      by_cases ht : t.val < m - 1
      · have hnt : nextI t = ⟨t.val + 1, by omega⟩ :=
          Fin.ext (by dsimp [nextI]; exact Nat.mod_eq_of_lt (by omega))
        rw [hnt]
        exact hg_adj t.val ht
      · have htm : t = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
        have hnt : nextI t = ⟨0, hm1⟩ := Fin.ext (by
          dsimp [nextI]; rw [htm]; dsimp; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
        rw [hnt, htm, hg0, ← hnext_last]
        exact hg_anc
    · intro i hiM j hj
      have ht1notK : unrot i ∉ K := fun hK => (Finset.mem_filter.mp hK).2 (by rwa [hrot_unrot i])
      refine hg_ch (unrot i) (unrot j) (by have := (unrot i).isLt; omega) (by have := (unrot j).isLt; omega) ht1notK ?_
      rw [hrot_unrot i, hrot_unrot j]
      exact hj
    · intro i hout
      have htK : unrot i ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hM' =>
        hout (by rw [hrot_unrot i] at hM'; exact (Finset.mem_filter.mp hM').2)⟩
      obtain ⟨r, hr⟩ := hidxK (unrot i) htK
      have hgr : g (unrot i) = cK r := by
        rw [← hr]; exact hgK r (by have := (Ks[r.val]'r.isLt).isLt; omega)
      rw [hgr]
      have hmem := hcKL r
      have hri : rot (Ks[r.val]'r.isLt) = i := by rw [hr, hrot_unrot i]
      dsimp only [L] at hmem
      rw [hri, dite_eq_left hout] at hmem
      exact (Finset.mem_filter.mp hmem).2

/-- **Claim B2 (`graphB_at_most_one_211`):** No two distinct `(2, 1, 1)`-vertices are connected
in `graphB G hM`. -/
theorem graphB_at_most_one_211 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {u₀ v₀ : V} (hu₀ : is211 G u₀) (hv₀ : is211 G v₀) (hne₀ : u₀ ≠ v₀)
    (hreach : (graphB G hM).Reachable u₀ v₀) : False := by
  let B := graphB G hM
  -- Pick a shortest path in B between ANY two distinct (2, 1, 1)-vertices!
  have hex : ∃ n, ∃ u v : V, is211 G u ∧ is211 G v ∧ u ≠ v ∧ ∃ p : B.Walk u v, p.IsPath ∧ p.length = n := by
    obtain ⟨w⟩ := hreach
    exact ⟨w.toPath.1.length, u₀, v₀, hu₀, hv₀, hne₀, w.toPath.1, w.toPath.2, rfl⟩
  set m := Nat.find hex
  obtain ⟨u, v, hu211, hv211, huv, p, hp, hpm⟩ := Nat.find_spec hex
  change p.length = m at hpm
  have hmin : ∀ {a b : V}, is211 G a → is211 G b → a ≠ b →
      ∀ (q : B.Walk a b), q.IsPath → m ≤ q.length :=
    fun {a b} ha hb hab q hq => Nat.find_min' hex ⟨a, b, ha, hb, hab, q, hq, rfl⟩
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hlen0 : p.length = 0 := by omega
    exact huv (Walk.eq_of_length_eq_zero hlen0)
  -- Vertices w i = p.getVert i for i = 0 .. m, all distinct and in VB G!
  let w : Fin (m + 1) → V := fun i => p.getVert i.val
  have hw0 : w ⟨0, by omega⟩ = u := Walk.getVert_zero p
  have hwm : w ⟨m, by omega⟩ = v := by simp [w, ← hpm]
  have hw_inj : Function.Injective w := by
    intro a b hab
    have hnodup := hp.support_nodup
    have hsup_len : p.support.length = m + 1 := by rw [Walk.length_support, hpm]
    have hget : ∀ i : Fin (m + 1), p.support[i.val]'(by have := i.isLt; omega) = w i :=
      fun i => Walk.support_getElem_eq_getVert p (by have := i.isLt; omega)
    have hidx : (⟨a.val, by have := a.isLt; omega⟩ : Fin p.support.length) = ⟨b.val, by have := b.isLt; omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) ((hget a).trans (hab.trans (hget b).symm))
    exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; exact this)
  have hw_adj : ∀ (i : ℕ) (hi : i < m), B.Adj (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩) :=
    fun i hi => p.adj_getVert_succ (by rw [hpm]; exact hi)
  have hw_VB : ∀ i : Fin (m + 1), w i ∈ VB G := fun i => by
    by_cases hi : i.val < m
    · exact (hw_adj i.val hi).1
    · have him : i.val = m := by have := i.isLt; omega
      have := (hw_adj (m - 1) (by omega)).2.1
      convert this using 1; exact congrArg w (Fin.ext (by dsimp; omega))
  -- Every internal vertex w i (0 < i < m) is (1, 1, 1) (cannot be (2, 1, 1) by minimality of m)!
  have hw_int_111 : ∀ (i : ℕ) (h0 : 0 < i) (hm' : i < m), is111 G (w ⟨i, by omega⟩) := by
    intro i h0 hm'
    rcases (mem_VB G).mp (hw_VB ⟨i, by omega⟩) with h211 | h111
    · exfalso
      have hne_ui : u ≠ w ⟨i, by omega⟩ := fun h => by
        have := congrArg Fin.val (hw_inj (hw0.trans h)); simp at this; omega
      let q := p.takeUntil (w ⟨i, by omega⟩) (Walk.getVert_mem_support p i)
      have hq_path : q.IsPath := hp.takeUntil _
      have hq_lt : q.length < m := by
        let hdrop := p.dropUntil (w ⟨i, by omega⟩) (Walk.getVert_mem_support p i)
        have hspec := Walk.take_spec p (Walk.getVert_mem_support p i)
        have hadd : q.length + hdrop.length = p.length := by
          dsimp only [q, hdrop]; rw [← Walk.length_append, hspec]
        have hne_iv : w ⟨i, by omega⟩ ≠ v := fun h => by
          have := congrArg Fin.val (hw_inj (h.trans hwm.symm)); dsimp at this; omega
        have hdrop_pos : 1 ≤ hdrop.length := by
          by_contra h0; exact hne_iv (Walk.eq_of_length_eq_zero (p := hdrop) (by omega))
        omega
      have := hmin hu211 h211 hne_ui q hq_path
      omega
    · exact h111
  -- No B-chords among vertices of p (since B is acyclic)!
  have hno_chord : ∀ a b : Fin (m + 1), B.Adj (w a) (w b) → a.val + 1 = b.val ∨ b.val + 1 = a.val := by
    intro a b hab
    by_contra hnc
    push Not at hnc
    have hne : a ≠ b := fun h => B.loopless.irrefl (w a) (h ▸ hab)
    -- Without loss of generality a.val < b.val (with a.val + 2 ≤ b.val)
    have haux : ∀ x y : Fin (m + 1), x.val + 2 ≤ y.val → B.Adj (w x) (w y) → False := by
      intro x y hxy hxy_adj
      -- Build path from w x to w y along p, close with edge hxy_adj.symm -> cycle in B!
      have hex_walk : ∀ (d : ℕ) (hd : d ≤ y.val - x.val),
          ∃ q : B.Walk (w x) (w ⟨x.val + d, by have := y.isLt; omega⟩),
            q.length = d ∧ q.support = (List.range (d + 1)).map (fun t => p.getVert (x.val + t)) := by
        intro d hd
        induction d with
        | zero =>
          refine ⟨(Walk.nil : B.Walk (w x) (w x)).copy rfl (congrArg w (Fin.ext (Nat.add_zero x.val).symm)),
            by simp, by simp [w]⟩
        | succ d ih =>
          obtain ⟨q, hql, hqs⟩ := ih (by omega)
          have hadj := hw_adj (x.val + d) (by have := y.isLt; omega)
          refine ⟨q.concat hadj, by simp [hql], ?_⟩
          rw [Walk.support_concat, hqs, List.range_succ (n := d + 1), List.map_append, List.map_singleton]
      obtain ⟨q, hql, hqs⟩ := hex_walk (y.val - x.val) le_rfl
      have hy_eq : (⟨x.val + (y.val - x.val), by have := y.isLt; omega⟩ : Fin (m + 1)) = y := Fin.ext (by dsimp; omega)
      let q' : B.Walk (w x) (w y) := q.copy rfl (congrArg w hy_eq)
      let cyc : B.Walk (w x) (w x) := q'.concat hxy_adj.symm
      have hcyc_len : cyc.length = y.val - x.val + 1 := by simp [cyc, q', hql]
      have hcyc_sup : cyc.support =
          (List.range (y.val - x.val + 1)).map (fun t => p.getVert (x.val + t)) ++ [w x] := by
        rw [Walk.support_concat, Walk.support_copy, hqs]
      have htail_nd : cyc.support.tail.Nodup := by
        have ht_eq : cyc.support.tail =
            ((List.range (y.val - x.val)).map (fun t => p.getVert (x.val + (t + 1)))) ++ [w x] := by
          rw [hcyc_sup, List.range_succ_eq_map, List.map_cons, List.cons_append, List.tail_cons,
            List.map_map, Function.comp_def]
        rw [ht_eq, List.nodup_append]
        refine ⟨?_, List.nodup_singleton _, ?_⟩
        · rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro t1 ht1 t2 ht2 heq
          have ht1' := List.mem_range.mp ht1
          have ht2' := List.mem_range.mp ht2
          have h1 : w ⟨x.val + (t1 + 1), by have := y.isLt; omega⟩ = w ⟨x.val + (t2 + 1), by have := y.isLt; omega⟩ := heq
          have hv := congrArg Fin.val (hw_inj h1); dsimp at hv; omega
        · intro z hz z2 hz2
          rw [List.mem_singleton] at hz2; subst hz2; rintro rfl
          simp only [List.mem_map, List.mem_range] at hz
          obtain ⟨t, ht, heq⟩ := hz
          have h1 : w ⟨x.val + (t + 1), by have := y.isLt; omega⟩ = w x := heq
          have hv := congrArg Fin.val (hw_inj h1); dsimp at hv; omega
      have hcyc_ne : cyc ≠ Walk.nil := fun h => by rw [h] at hcyc_len; simp at hcyc_len
      have hcyc_trail : cyc.IsTrail := by
        have hedges_get : ∀ {a₁ b₁ : V} (r : B.Walk a₁ b₁) (k : ℕ) (hk : k < r.length),
            r.edges[k]'(by rw [Walk.length_edges]; exact hk) = s(r.getVert k, r.getVert (k + 1)) := by
          intro a₁ b₁ r; induction r with
          | nil => intro k hk; simp at hk
          | cons _ _ ih => intro k hk; cases k with | zero => simp | succ k => simpa using ih k (by simpa using hk)
        rw [Walk.isTrail_def, List.nodup_iff_injective_getElem]
        intro a₁ b₁ hab₁
        have ha_lt : a₁.val < cyc.length := Walk.length_edges cyc ▸ a₁.isLt
        have hb_lt : b₁.val < cyc.length := Walk.length_edges cyc ▸ b₁.isLt
        have hab' : s(cyc.getVert a₁.val, cyc.getVert (a₁.val + 1)) =
            s(cyc.getVert b₁.val, cyc.getVert (b₁.val + 1)) :=
          (hedges_get cyc a₁.val ha_lt).symm.trans (hab₁.trans (hedges_get cyc b₁.val hb_lt))
        rw [Sym2.eq_iff] at hab'
        have htl : cyc.support.tail.length = cyc.length := by rw [List.length_tail, Walk.length_support]; omega
        have hgt : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ cyc.length),
            cyc.support.tail[k - 1]'(by omega) = cyc.getVert k := fun k hk1 hkl => by
          rw [List.getElem_tail, Walk.support_getElem_eq_getVert cyc]; congr 1; omega
        have hinj : ∀ k₁ k₂, 1 ≤ k₁ → k₁ ≤ cyc.length → 1 ≤ k₂ → k₂ ≤ cyc.length →
            cyc.getVert k₁ = cyc.getVert k₂ → k₁ = k₂ := fun k₁ k₂ h1 h1' h2 h2' heq => by
          have hidx : (⟨k₁ - 1, by omega⟩ : Fin cyc.support.tail.length) = ⟨k₂ - 1, by omega⟩ :=
            (List.nodup_iff_injective_getElem.mp htail_nd)
              ((hgt k₁ h1 h1').trans (heq.trans (hgt k₂ h2 h2').symm))
          have hv := congrArg Fin.val hidx; dsimp at hv; omega
        rcases hab' with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by have := hinj (a₁.val + 1) (b₁.val + 1) (by omega) (by omega) (by omega) (by omega) h2; omega)
        · exfalso
          by_cases ha0 : a₁.val = 0
          · have h0 : cyc.getVert 0 = cyc.getVert cyc.length := by simp
            rw [ha0, h0] at h1
            have hbl := (hinj cyc.length (b₁.val + 1) (by omega) le_rfl (by omega) (by omega) h1).symm
            have h2' : cyc.getVert 1 = cyc.getVert b₁.val := by simpa [ha0] using h2
            have hb1 := (hinj 1 b₁.val le_rfl (by omega) (by omega) (by omega) h2').symm; omega
          · by_cases hb0 : b₁.val = 0
            · have h0 : cyc.getVert 0 = cyc.getVert cyc.length := by simp
              rw [hb0, h0] at h2
              have hal := hinj (a₁.val + 1) cyc.length (by omega) (by omega) (by omega) le_rfl h2
              have h1' : cyc.getVert a₁.val = cyc.getVert 1 := by simpa [hb0] using h1
              have ha1 := hinj a₁.val 1 (by omega) (by omega) le_rfl (by omega) h1'; omega
            · have h1' := hinj a₁.val (b₁.val + 1) (by omega) (by omega) (by omega) (by omega) h1
              have h2' := hinj (a₁.val + 1) b₁.val (by omega) (by omega) (by omega) (by omega) h2; omega
      exact graphB_isAcyclic hM cyc (by rw [Walk.isCycle_def]; exact ⟨hcyc_trail, hcyc_ne, htail_nd⟩)
    by_cases hlt : a.val < b.val
    · exact haux a b (by omega) hab
    · exact haux b a (by omega) hab.symm
  -- Delete X = Finset.univ.image w!
  let X : Finset V := Finset.univ.image w
  have hX : X ⊆ V3 G := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact VB_subset_V3 G (hw_VB i)
  obtain ⟨f⟩ := hM.hom_delSet (X := X) ⟨u, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hw0⟩⟩
  -- For each i : Fin (m + 1), characterize all 3 darts of w i!
  -- Every 1-thread leaving w i that does NOT go to w (i - 1) or w (i + 1) MUST leave X!
  have h1_other_out : ∀ (i : Fin (m + 1)) (y : V) (hy : G.Adj (w i) y) (ht1 : tLen G (w i) y = 1),
      (∀ (hi : i.val < m), otherEnd G (w i) y ≠ w ⟨i.val + 1, by omega⟩) →
      (∀ (hi : 0 < i.val), otherEnd G (w i) y ≠ w ⟨i.val - 1, by omega⟩) →
      otherEnd G (w i) y ∉ X := by
    intro i y hy ht1 hne_r hne_l hin
    obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hin
    have hadj : B.Adj (w i) (w j) := ⟨hw_VB i, hw_VB j, y, hy, ht1, hjeq.symm⟩
    rcases hno_chord i j hadj with h1 | h2
    · exact hne_r (by have := j.isLt; omega) (hjeq.symm.trans (congrArg w (Fin.ext h1.symm)))
    · exact hne_l (by omega) (hjeq.symm.trans (congrArg w (Fin.ext (by dsimp; omega))))
  -- Extract the path darts along w:
  -- For 0 ≤ i < m: yR i from w i to w (i + 1); yL (i + 1) = otherPrev of yR i from w (i + 1) to w i!
  have hex_yR : ∀ i : Fin m, ∃ y, G.Adj (w ⟨i.val, by omega⟩) y ∧
      tLen G (w ⟨i.val, by omega⟩) y = 1 ∧ otherEnd G (w ⟨i.val, by omega⟩) y = w ⟨i.val + 1, by omega⟩ :=
    fun i => (hw_adj i.val i.isLt).2.2
  choose yR hyR_adj hyR_t hyR_end using hex_yR
  -- Note: at any w i, if y is a 1-thread ending at w (i + 1), then y = yR i (by no_parallel_1threads_VB)!
  have hyR_uniq : ∀ (i : Fin m) (y : V), G.Adj (w ⟨i.val, by omega⟩) y →
      tLen G (w ⟨i.val, by omega⟩) y = 1 → otherEnd G (w ⟨i.val, by omega⟩) y = w ⟨i.val + 1, by omega⟩ →
      y = yR i := fun i y hy ht1 hend => by
    by_contra hne
    exact no_parallel_1threads_VB hM (hw_VB ⟨i.val, by omega⟩) (hw_VB ⟨i.val + 1, by omega⟩)
      hy (hyR_adj i) hne ht1 (hyR_t i) hend (hyR_end i)
  let yL : Fin m → V := fun i => otherPrev G (w ⟨i.val, by omega⟩) (yR i)
  have hyL_adj : ∀ i : Fin m, G.Adj (w ⟨i.val + 1, by omega⟩) (yL i) := fun i => by
    dsimp [yL]; rw [← hyR_end i]; exact otherDart_adj G (hyR_adj i)
  have hyL_t : ∀ i : Fin m, tLen G (w ⟨i.val + 1, by omega⟩) (yL i) = 1 := fun i => by
    dsimp [yL]; rw [← hyR_end i, tLen_otherDart G hM.minDeg_ge_two
      ((mem_V3 G).mp (VB_subset_V3 G (hw_VB ⟨i.val, by omega⟩))) (hyR_adj i), hyR_t i]
  have hyL_end : ∀ i : Fin m, otherEnd G (w ⟨i.val + 1, by omega⟩) (yL i) = w ⟨i.val, by omega⟩ := fun i => by
    dsimp [yL]; rw [← hyR_end i]
    exact congrArg Prod.fst (otherDart_otherDart G hM.minDeg_ge_two
      ((mem_V3 G).mp (VB_subset_V3 G (hw_VB ⟨i.val, by omega⟩))) (hyR_adj i))
  have hyL_uniq : ∀ (i : Fin m) (y : V), G.Adj (w ⟨i.val + 1, by omega⟩) y →
      tLen G (w ⟨i.val + 1, by omega⟩) y = 1 → otherEnd G (w ⟨i.val + 1, by omega⟩) y = w ⟨i.val, by omega⟩ →
      y = yL i := fun i y hy ht1 hend => by
    by_contra hne
    exact no_parallel_1threads_VB hM (hw_VB ⟨i.val + 1, by omega⟩) (hw_VB ⟨i.val, by omega⟩)
      hy (hyL_adj i) hne ht1 (hyL_t i) hend (hyL_end i)
  -- For each internal vertex i (0 < i < m), its unique external 1-thread gives a list L_i of size 3!
  have hint_ext : ∀ (i : ℕ) (h0 : 0 < i) (hm' : i < m),
      ∃ col_ext : Fin 5, ∀ y (hy : G.Adj (w ⟨i, by omega⟩) y),
        y ≠ yL ⟨i - 1, by omega⟩ → y ≠ yR ⟨i, hm'⟩ →
        ∃ hout : otherEnd G (w ⟨i, by omega⟩) y ∉ X,
          tLen G (w ⟨i, by omega⟩) y = 1 ∧
          f ⟨otherEnd G (w ⟨i, by omega⟩) y, hM.mem_sdiff_delSet_of_V3 hX
            ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hw_VB ⟨i, by omega⟩))) hy).1) hout⟩ = col_ext := by
    intro i h0 hm'
    have h111 := hw_int_111 i h0 hm'
    have hall1 : ∀ y, G.Adj (w ⟨i, by omega⟩) y → tLen G (w ⟨i, by omega⟩) y = 1 := by
      intro y hy
      have hsum := cntLen_sum_eq_deg hM (VB_subset_V3 G (hw_VB ⟨i, by omega⟩))
      have hdeg := h111.1
      have hc1 := h111.2
      have hc0 : cntLen G (w ⟨i, by omega⟩) 0 = 0 := by omega
      have hc2 : cntLen G (w ⟨i, by omega⟩) 2 = 0 := by omega
      have hge1 := tLen_ne_zero_of_mem_VB hM (hw_VB ⟨i, by omega⟩) hy
      have hle2 := hM.tLen_le_two (VB_subset_V3 G (hw_VB ⟨i, by omega⟩)) hy
      by_contra hne1
      have ht2 : tLen G (w ⟨i, by omega⟩) y = 2 := by omega
      have hpos : 0 < cntLen G (w ⟨i, by omega⟩) 2 :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hy, ht2⟩⟩
      omega
    have hLR_ne : yL ⟨i - 1, by omega⟩ ≠ yR ⟨i, hm'⟩ := by
      intro heq
      have h1 := hyL_end ⟨i - 1, by omega⟩
      have h2 := hyR_end ⟨i, hm'⟩
      have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, heq] at h1
      have := congrArg Fin.val (hw_inj (h1.symm.trans h2)); dsimp at this; omega
    have hyL_adj' : G.Adj (w ⟨i, by omega⟩) (yL ⟨i - 1, by omega⟩) := by
      have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hidx]; exact hyL_adj ⟨i - 1, by omega⟩
    have hrem : ((G.neighborFinset (w ⟨i, by omega⟩)) \ {yL ⟨i - 1, by omega⟩, yR ⟨i, hm'⟩}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hyL_adj'
        · exact (G.mem_neighborFinset _ _).mpr (hyR_adj ⟨i, hm'⟩)),
        G.card_neighborFinset_eq_degree, h111.1, Finset.card_pair hLR_ne]
    obtain ⟨ye, hye⟩ := Finset.card_eq_one.mp hrem
    have hye_mem : ye ∈ (G.neighborFinset (w ⟨i, by omega⟩)) \ {yL ⟨i - 1, by omega⟩, yR ⟨i, hm'⟩} := by
      rw [hye]; simp
    obtain ⟨hye_nb, hye_not⟩ := Finset.mem_sdiff.mp hye_mem
    have hye_adj : G.Adj (w ⟨i, by omega⟩) ye := (G.mem_neighborFinset _ _).mp hye_nb
    have hye_t1 : tLen G (w ⟨i, by omega⟩) ye = 1 := hall1 ye hye_adj
    have hye_out : otherEnd G (w ⟨i, by omega⟩) ye ∉ X := by
      refine h1_other_out ⟨i, by omega⟩ ye hye_adj hye_t1 (fun _ hend => ?_) (fun _ hend => ?_)
      · have := hyR_uniq ⟨i, hm'⟩ ye hye_adj hye_t1 hend
        exact hye_not (by simp [this])
      · have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
        have := hyL_uniq ⟨i - 1, by omega⟩ ye (by rwa [hidx]) (by rwa [hidx]) (by rwa [hidx])
        exact hye_not (by simp [this])
    refine ⟨f ⟨otherEnd G (w ⟨i, by omega⟩) ye, hM.mem_sdiff_delSet_of_V3 hX
      ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hw_VB ⟨i, by omega⟩))) hye_adj).1) hye_out⟩,
      fun y hy hneL hneR => ?_⟩
    have hy_eq : y = ye := by
      have : y ∈ (G.neighborFinset (w ⟨i, by omega⟩)) \ {yL ⟨i - 1, by omega⟩, yR ⟨i, hm'⟩} :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hy, by simp [hneL, hneR]⟩
      rw [hye, Finset.mem_singleton] at this; exact this
    subst hy_eq
    exact ⟨hye_out, hye_t1, rfl⟩
  -- Build a StrongPath matrix M from w 0 = u to w m = v!
  have hpath_mat : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m),
      ∃ M : Fin 5 → Finset (Fin 5), StrongPath M ∧
        ∀ cu ck : Fin 5, ck ∈ M cu →
          ∃ g : Fin (k + 1) → Fin 5,
            g ⟨0, by omega⟩ = cu ∧ g ⟨k, by omega⟩ = ck ∧
            (∀ (i : ℕ) (hi : i < k), ¬ (cycleGraph 5).Adj (g ⟨i, by omega⟩) (g ⟨i + 1, by omega⟩)) ∧
            (∀ (i : ℕ) (h0 : 0 < i) (hi : i < k) (y : V) (hy : G.Adj (w ⟨i, by omega⟩) y),
              y ≠ yL ⟨i - 1, by omega⟩ → y ≠ yR ⟨i, by omega⟩ →
              ∀ hout : otherEnd G (w ⟨i, by omega⟩) y ∉ X,
                threadCompat (tLen G (w ⟨i, by omega⟩) y) (g ⟨i, by omega⟩)
                  (f ⟨otherEnd G (w ⟨i, by omega⟩) y, hM.mem_sdiff_delSet_of_V3 hX
                    ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hw_VB ⟨i, by omega⟩))) hy).1) hout⟩)) := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨nonAdjSet, strongPath_nonAdj, fun cu c1 hc1 => ?_⟩
        refine ⟨fun i => if i.val = 0 then cu else c1, by simp, by simp, ?_, fun i h0 hi => by omega⟩
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using mem_nonAdjSet.mp hc1
      · obtain ⟨M, hMsp, hMext⟩ := ih (by omega) (by omega)
        obtain ⟨col_ext, hcol_ext⟩ := hint_ext k (by omega) (by omega)
        refine ⟨fun a => nonAdjImage (M a ∩ nonAdjSet col_ext),
          strongPath_step hMsp (by rw [card_nonAdjSet]), fun cu ck1 hck1 => ?_⟩
        obtain ⟨ck, hck_in, hck_adj⟩ := mem_nonAdjImage.mp hck1
        obtain ⟨hckM, hckNA⟩ := Finset.mem_inter.mp hck_in
        obtain ⟨g, hg0, hgk, hgadj, hgext⟩ := hMext cu ck hckM
        refine ⟨fun i => if hi : i.val ≤ k then g ⟨i.val, by omega⟩ else ck1,
          by simp only [Nat.zero_le, ↓reduceDIte]; exact hg0, by simp, ?_, ?_⟩
        · intro i hi
          by_cases hik : i < k
          · have hi1 : i + 1 ≤ k := by omega
            simp only [show i ≤ k by omega, hi1, ↓reduceDIte]
            exact hgadj i hik
          · have hieq : i = k := by omega
            subst hieq
            have hnot : ¬ (i + 1 ≤ i) := by omega
            simp only [le_rfl, hnot, ↓reduceDIte, hgk]
            exact hck_adj
        · intro i h0 hi y hy hneL hneR hout
          by_cases hik : i < k
          · simp only [show i ≤ k by omega, ↓reduceDIte]
            exact hgext i h0 hik y hy hneL hneR hout
          · have hieq : i = k := by omega
            subst hieq
            simp only [le_rfl, ↓reduceDIte, hgk]
            obtain ⟨_, ht1, hfeq⟩ := hcol_ext y hy hneL hneR
            rw [hfeq, ht1, threadCompat]
            exact fun h => (mem_nonAdjSet.mp hckNA) h.symm
  obtain ⟨M, hMsp, hMext⟩ := hpath_mat m hm1 le_rfl
  -- Now extract the 2 remaining darts of u = w 0 (one 1-thread y1u leaving X, one 2-thread y2u)
  -- and the 2 remaining darts of v = w m (one 1-thread y1v leaving X, one 2-thread y2v)!
  have extract_211 : ∀ (x ypath : V), is211 G x → G.Adj x ypath → tLen G x ypath = 1 →
      ∃ y1 y2 : V, G.Adj x y1 ∧ G.Adj x y2 ∧ tLen G x y1 = 1 ∧ tLen G x y2 = 2 ∧
        y1 ≠ ypath ∧ y2 ≠ ypath ∧ y1 ≠ y2 ∧
        ∀ y, G.Adj x y → y = ypath ∨ y = y1 ∨ y = y2 := by
    intro x ypath hx211 hyp ht1
    have hN2 : ((G.neighborFinset x).filter (fun y => tLen G x y = 2)).card = 1 := hx211.2.1
    obtain ⟨y2, hy2_eq⟩ := Finset.card_eq_one.mp hN2
    have hy2_f : y2 ∈ (G.neighborFinset x).filter (fun y => tLen G x y = 2) := by rw [hy2_eq]; simp
    obtain ⟨hy2_nb, hy2_t2⟩ := Finset.mem_filter.mp hy2_f
    have hy2_adj : G.Adj x y2 := (G.mem_neighborFinset x y2).mp hy2_nb
    have hy2_ne : y2 ≠ ypath := fun h => by rw [h, ht1] at hy2_t2; omega
    have hrem : ((G.neighborFinset x) \ {ypath, y2}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (G.mem_neighborFinset x _).mpr hyp
        · exact (G.mem_neighborFinset x _).mpr hy2_adj),
        G.card_neighborFinset_eq_degree, hx211.1, Finset.card_pair hy2_ne.symm]
    obtain ⟨y1, hy1_eq⟩ := Finset.card_eq_one.mp hrem
    have hy1_m : y1 ∈ (G.neighborFinset x) \ {ypath, y2} := by rw [hy1_eq]; simp
    obtain ⟨hy1_nb, hy1_not⟩ := Finset.mem_sdiff.mp hy1_m
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy1_not
    have hy1_adj : G.Adj x y1 := (G.mem_neighborFinset x y1).mp hy1_nb
    have hy1_t1 : tLen G x y1 = 1 := by
      have hxV3 : x ∈ V3 G := (mem_V3 G).mpr (by have := hx211.1; omega)
      have hge1 := tLen_ne_zero_of_mem_VB hM ((mem_VB G).mpr (Or.inl hx211)) hy1_adj
      have hle2 := hM.tLen_le_two hxV3 hy1_adj
      by_contra hne1
      have ht2 : tLen G x y1 = 2 := by omega
      have : y1 ∈ (G.neighborFinset x).filter (fun y => tLen G x y = 2) :=
        Finset.mem_filter.mpr ⟨hy1_nb, ht2⟩
      rw [hy2_eq, Finset.mem_singleton] at this
      exact hy1_not.2 this
    refine ⟨y1, y2, hy1_adj, hy2_adj, hy1_t1, hy2_t2, hy1_not.1, hy2_ne, hy1_not.2, fun y hy => ?_⟩
    by_cases h12 : y ∈ ({ypath, y2} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h12
      rcases h12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · have : y ∈ (G.neighborFinset x) \ {ypath, y2} :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hy, h12⟩
      rw [hy1_eq, Finset.mem_singleton] at this
      exact Or.inr (Or.inl this)
  have hyR0_adj : G.Adj u (yR ⟨0, hm1⟩) := by rw [← hw0]; exact hyR_adj ⟨0, hm1⟩
  have hyR0_t : tLen G u (yR ⟨0, hm1⟩) = 1 := by rw [← hw0]; exact hyR_t ⟨0, hm1⟩
  have hyLm_adj : G.Adj v (yL ⟨m - 1, by omega⟩) := by
    have hidx : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    have h := hyL_adj ⟨m - 1, by omega⟩
    rwa [hidx, hwm] at h
  have hyLm_t : tLen G v (yL ⟨m - 1, by omega⟩) = 1 := by
    have hidx : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    have h := hyL_t ⟨m - 1, by omega⟩
    rwa [hidx, hwm] at h
  obtain ⟨y1u, y2u, hy1u_adj, hy2u_adj, hy1u_t, hy2u_t, hy1u_ne, hy2u_ne, hy12u, hu_all⟩ :=
    extract_211 u (yR ⟨0, hm1⟩) hu211 hyR0_adj hyR0_t
  obtain ⟨y1v, y2v, hy1v_adj, hy2v_adj, hy1v_t, hy2v_t, hy1v_ne, hy2v_ne, hy12v, hv_all⟩ :=
    extract_211 v (yL ⟨m - 1, by omega⟩) hv211 hyLm_adj hyLm_t
  -- Both y1u and y1v MUST leave X!
  have hy1u_out : otherEnd G u y1u ∉ X := by
    rw [← hw0] at hy1u_adj hy1u_t ⊢
    refine h1_other_out ⟨0, by omega⟩ y1u hy1u_adj hy1u_t (fun _ hend => ?_) (fun h0 => by dsimp at h0; omega)
    exact hy1u_ne (hyR_uniq ⟨0, hm1⟩ y1u hy1u_adj hy1u_t hend)
  have hy1v_out : otherEnd G v y1v ∉ X := by
    rw [← hwm] at hy1v_adj hy1v_t ⊢
    refine h1_other_out ⟨m, by omega⟩ y1v hy1v_adj hy1v_t (fun hm' => by dsimp at hm'; omega) (fun _ hend => ?_)
    have hidx : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hy1v_ne (hyL_uniq ⟨m - 1, by omega⟩ y1v (by rwa [hidx]) (by rwa [hidx]) (by rwa [hidx]))
  let fu1 := f ⟨otherEnd G u y1u, hM.mem_sdiff_delSet_of_V3 hX
    ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two (by have := hu211.1; omega) hy1u_adj).1) hy1u_out⟩
  let fv1 := f ⟨otherEnd G v y1v, hM.mem_sdiff_delSet_of_V3 hX
    ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two (by have := hv211.1; omega) hy1v_adj).1) hy1v_out⟩
  -- Helper: finish given cu ∈ nonAdjSet fu1, cv ∈ nonAdjSet fv1 ∩ M cu, and 2-thread compatibility!
  have hfinish : ∀ cu cv : Fin 5, cu ∈ nonAdjSet fu1 → cv ∈ nonAdjSet fv1 → cv ∈ M cu →
      (otherEnd G u y2u = v → cu ≠ cv) →
      (∀ hout : otherEnd G u y2u ∉ X, cu ≠ f ⟨otherEnd G u y2u, hM.mem_sdiff_delSet_of_V3 hX
        ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two (by have := hu211.1; omega) hy2u_adj).1) hout⟩) →
      (∀ hout : otherEnd G v y2v ∉ X, cv ≠ f ⟨otherEnd G v y2v, hM.mem_sdiff_delSet_of_V3 hX
        ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two (by have := hv211.1; omega) hy2v_adj).1) hout⟩) →
      False := by
    intro cu cv hcu1 hcv1 hcvM h2uv h2u h2v
    obtain ⟨g, hg0, hgm, hgadj, hgext⟩ := hMext cu cv hcvM
    let cX : V → Fin 5 := fun x =>
      if hx : x ∈ X then g (Finset.mem_image.mp hx).choose else 0
    have hcX_w : ∀ i : Fin (m + 1), cX (w i) = g i := fun i => by
      have hiX : w i ∈ X := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simp only [cX, hiX, ↓reduceDIte]
      exact congrArg g (hw_inj (Finset.mem_image.mp hiX).choose_spec.2)
    have h2u_inX : otherEnd G u y2u ∈ X → otherEnd G u y2u = v := fun hin => by
      obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hin
      by_cases hj0 : j.val = 0
      · exfalso; apply hM.no_loop_thread (VB_subset_V3 G (hw_VB ⟨0, by omega⟩)) (by rwa [hw0])
        rw [hw0, ← hjeq, show j = ⟨0, by omega⟩ from Fin.ext hj0, hw0]
      · by_cases hjm : j.val = m
        · rw [← hjeq, show j = ⟨m, by omega⟩ from Fin.ext hjm, hwm]
        · exfalso
          have h111 : is111 G (w j) := by convert hw_int_111 j.val (by omega) (by omega)
          have hpr_adj : G.Adj (w j) (otherPrev G u y2u) := by rw [hjeq]; exact otherDart_adj G hy2u_adj
          have hpr_t2 : tLen G (w j) (otherPrev G u y2u) = 2 := by
            rw [hjeq, tLen_otherDart G hM.minDeg_ge_two (by have := hu211.1; omega) hy2u_adj, hy2u_t]
          have hsum := cntLen_sum_eq_deg hM (VB_subset_V3 G (hw_VB j))
          have hpos : 0 < cntLen G (w j) 2 :=
            Finset.card_pos.mpr ⟨otherPrev G u y2u, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpr_adj, hpr_t2⟩⟩
          have hdeg := h111.1; have hc1 := h111.2; omega
    have h2v_inX : otherEnd G v y2v ∈ X → otherEnd G v y2v = u := fun hin => by
      obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hin
      by_cases hjm : j.val = m
      · exfalso; apply hM.no_loop_thread (VB_subset_V3 G (hw_VB ⟨m, by omega⟩)) (by rwa [hwm])
        rw [hwm, ← hjeq, show j = ⟨m, by omega⟩ from Fin.ext hjm, hwm]
      · by_cases hj0 : j.val = 0
        · rw [← hjeq, show j = ⟨0, by omega⟩ from Fin.ext hj0, hw0]
        · exfalso
          have h111 : is111 G (w j) := by convert hw_int_111 j.val (by omega) (by omega)
          have hpr_adj : G.Adj (w j) (otherPrev G v y2v) := by rw [hjeq]; exact otherDart_adj G hy2v_adj
          have hpr_t2 : tLen G (w j) (otherPrev G v y2v) = 2 := by
            rw [hjeq, tLen_otherDart G hM.minDeg_ge_two (by have := hv211.1; omega) hy2v_adj, hy2v_t]
          have hsum := cntLen_sum_eq_deg hM (VB_subset_V3 G (hw_VB j))
          have hpos : 0 < cntLen G (w j) 2 :=
            Finset.card_pos.mpr ⟨otherPrev G v y2v, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpr_adj, hpr_t2⟩⟩
          have hdeg := h111.1; have hc1 := h111.2; omega
    have h2v_implies_2u : otherEnd G v y2v = u → otherEnd G u y2u = v := fun h => by
      have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv211.1; omega) hy2v_adj
      have hpr_adj : G.Adj u (otherPrev G v y2v) := by rw [← h]; exact otherDart_adj G hy2v_adj
      have hpr_t2 : tLen G u (otherPrev G v y2v) = 2 := by
        rw [← h, tLen_otherDart G hM.minDeg_ge_two (by have := hv211.1; omega) hy2v_adj, hy2v_t]
      rcases hu_all _ hpr_adj with h1 | h1 | h1
      · rw [h1, hyR0_t] at hpr_t2; omega
      · rw [h1, hy1u_t] at hpr_t2; omega
      · rw [← h1, ← h]; exact congrArg Prod.fst ho
    refine hM.no_extend_on_X hX f cX ?_ ?_
    · intro a ha y hay hend
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [hcX_w i]
      by_cases hi0 : i.val = 0
      · obtain rfl : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi0
        rw [hw0] at hay hend ⊢
        rcases hu_all y hay with rfl | rfl | rfl
        · rw [hyR0_t, ← hw0, hyR_end ⟨0, hm1⟩, hcX_w ⟨1, by omega⟩]
          exact hgadj 0 hm1
        · exact absurd hend hy1u_out
        · have hev := h2u_inX hend
          rw [hy2u_t, hev, ← hwm, hcX_w ⟨m, by omega⟩, hg0, hgm]
          exact h2uv hev
      · by_cases him : i.val = m
        · obtain rfl : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
          rw [hwm] at hay hend ⊢
          rcases hv_all y hay with rfl | rfl | rfl
          · have hidx : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
            have hLend := hyL_end ⟨m - 1, by omega⟩
            rw [hidx, hwm] at hLend
            rw [hyLm_t, hLend, hcX_w ⟨m - 1, by omega⟩]
            have h := hgadj (m - 1) (by omega)
            rw [show (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from hidx] at h
            exact fun hba => h hba.symm
          · exact absurd hend hy1v_out
          · have heu := h2v_inX hend
            rw [hy2v_t, heu, ← hw0, hcX_w ⟨0, by omega⟩, hg0, hgm]
            exact (h2uv (h2v_implies_2u heu)).symm
        · -- Internal vertex 0 < i < m
          by_cases hL : y = yL ⟨i.val - 1, by omega⟩
          · subst hL
            have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
            have hLt := hyL_t ⟨i.val - 1, by omega⟩
            have hLend := hyL_end ⟨i.val - 1, by omega⟩
            rw [hidx] at hLt hLend
            rw [hLt, hLend, hcX_w ⟨i.val - 1, by omega⟩]
            have h := hgadj (i.val - 1) (by omega)
            rw [show (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i from hidx] at h
            exact fun hba => h hba.symm
          · by_cases hR : y = yR ⟨i.val, by omega⟩
            · subst hR
              have hRt := hyR_t ⟨i.val, by omega⟩
              have hRend := hyR_end ⟨i.val, by omega⟩
              rw [show (⟨i.val, by omega⟩ : Fin (m + 1)) = i from rfl] at hRt hRend
              rw [hRt, hRend, hcX_w ⟨i.val + 1, by omega⟩]
              exact hgadj i.val (by omega)
            · exfalso
              obtain ⟨_, hcol⟩ := hint_ext i.val (by omega) (by omega)
              obtain ⟨hout, _, _⟩ := hcol y hay hL hR
              exact hout hend
    · intro a ha y hay hout
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [hcX_w i]
      by_cases hi0 : i.val = 0
      · obtain rfl : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi0
        rw [hg0]
        revert ha hay hout
        rw [hw0]
        intro ha hay hout
        rcases hu_all y hay with rfl | rfl | rfl
        · exfalso; apply hout; rw [← hw0, hyR_end ⟨0, hm1⟩]
          exact Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
        · simp only [hy1u_t, threadCompat]; exact fun h => (mem_nonAdjSet.mp hcu1) h.symm
        · simp only [hy2u_t, threadCompat]; exact h2u hout
      · by_cases him : i.val = m
        · obtain rfl : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
          rw [hgm]
          revert ha hay hout
          rw [hwm]
          intro ha hay hout
          rcases hv_all y hay with rfl | rfl | rfl
          · exfalso; apply hout
            have hidx : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
            have hLend := hyL_end ⟨m - 1, by omega⟩
            rw [hidx, hwm] at hLend
            rw [hLend]
            exact Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, rfl⟩
          · simp only [hy1v_t, threadCompat]; exact fun h => (mem_nonAdjSet.mp hcv1) h.symm
          · simp only [hy2v_t, threadCompat]; exact h2v hout
        · by_cases hL : y = yL ⟨i.val - 1, by omega⟩
          · exfalso; apply hout; subst hL
            have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
            have hLend := hyL_end ⟨i.val - 1, by omega⟩
            rw [hidx] at hLend
            rw [hLend]; exact Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩
          · by_cases hR : y = yR ⟨i.val, by omega⟩
            · exfalso; apply hout; subst hR
              have hRend := hyR_end ⟨i.val, by omega⟩
              rw [show (⟨i.val, by omega⟩ : Fin (m + 1)) = i from rfl] at hRend
              rw [hRend]; exact Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
            · exact hgext i.val (by omega) (by omega) y hay hL hR hout
  -- Now solve the 2-thread constraints in 10 lines!
  by_cases h2uv : otherEnd G u y2u = v
  · -- Shared 2-thread between u and v! Use strongPath_self_avoid_ge_four!
    have h4 := strongPath_self_avoid_ge_four hMsp (by rw [card_nonAdjSet] : 3 ≤ (nonAdjSet fu1).card)
    have hhit : 6 ≤ (Finset.univ.filter (fun cv : Fin 5 => ∃ cu ∈ nonAdjSet fu1, cu ≠ cv ∧ cv ∈ M cu)).card +
        (nonAdjSet fv1).card := by rw [card_nonAdjSet]; omega
    obtain ⟨cv, hcvS, hcv1⟩ := fin5_inter_nonempty hhit
    obtain ⟨_, cu, hcu1, hne, hcvM⟩ := Finset.mem_filter.mp hcvS
    exact hfinish cu cv hcu1 hcv1 hcvM (fun _ => hne)
      (fun hout => absurd (by rw [h2uv]; exact Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_univ _, hwm⟩) hout)
      (fun hout => by
        exfalso; apply hout
        have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hu211.1; omega) hy2u_adj
        have hpr_adj : G.Adj v (otherPrev G u y2u) := by rw [← h2uv]; exact otherDart_adj G hy2u_adj
        have hpr_t2 : tLen G v (otherPrev G u y2u) = 2 := by
          rw [← h2uv, tLen_otherDart G hM.minDeg_ge_two (by have := hu211.1; omega) hy2u_adj, hy2u_t]
        rcases hv_all _ hpr_adj with h1 | h1 | h1
        · rw [h1, hyLm_t] at hpr_t2; omega
        · rw [h1, hy1v_t] at hpr_t2; omega
        · rw [← h1, ← h2uv, show otherEnd G (otherEnd G u y2u) (otherPrev G u y2u) = u from congrArg Prod.fst ho]
          exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hw0⟩)
  · -- Both 2-threads leave X! Au has size ≥ 2, Av has size ≥ 2, |M(Au)| ≥ 4, 4 + 2 = 6 > 5!
    have h2u_out : otherEnd G u y2u ∉ X := by
      intro hin
      obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hin
      by_cases hj0 : j.val = 0
      · exact hM.no_loop_thread (VB_subset_V3 G (hw_VB ⟨0, by omega⟩)) (by rwa [hw0])
          (by rw [hw0, ← hjeq, show j = ⟨0, by omega⟩ from Fin.ext hj0, hw0])
      · by_cases hjm : j.val = m
        · exact h2uv (by rw [← hjeq, show j = ⟨m, by omega⟩ from Fin.ext hjm, hwm])
        · have h111 : is111 G (w j) := by convert hw_int_111 j.val (by omega) (by omega)
          have hpr_adj : G.Adj (w j) (otherPrev G u y2u) := by rw [hjeq]; exact otherDart_adj G hy2u_adj
          have hpr_t2 : tLen G (w j) (otherPrev G u y2u) = 2 := by
            rw [hjeq, tLen_otherDart G hM.minDeg_ge_two (by have := hu211.1; omega) hy2u_adj, hy2u_t]
          have hsum := cntLen_sum_eq_deg hM (VB_subset_V3 G (hw_VB j))
          have hpos : 0 < cntLen G (w j) 2 :=
            Finset.card_pos.mpr ⟨otherPrev G u y2u, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpr_adj, hpr_t2⟩⟩
          have hdeg := h111.1; have hc1 := h111.2; omega
    have h2v_out : otherEnd G v y2v ∉ X := by
      intro hin
      obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hin
      by_cases hjm : j.val = m
      · exact hM.no_loop_thread (VB_subset_V3 G (hw_VB ⟨m, by omega⟩)) (by rwa [hwm])
          (by rw [hwm, ← hjeq, show j = ⟨m, by omega⟩ from Fin.ext hjm, hwm])
      · by_cases hj0 : j.val = 0
        · apply h2uv
          have heu : otherEnd G v y2v = u := by
            rw [← hjeq, show j = ⟨0, by omega⟩ from Fin.ext hj0, hw0]
          have ho := otherDart_otherDart G hM.minDeg_ge_two (by have := hv211.1; omega) hy2v_adj
          have hpr_adj : G.Adj u (otherPrev G v y2v) := by rw [← heu]; exact otherDart_adj G hy2v_adj
          have hpr_t2 : tLen G u (otherPrev G v y2v) = 2 := by
            rw [← heu, tLen_otherDart G hM.minDeg_ge_two (by have := hv211.1; omega) hy2v_adj, hy2v_t]
          rcases hu_all _ hpr_adj with h1 | h1 | h1
          · rw [h1, hyR0_t] at hpr_t2; omega
          · rw [h1, hy1u_t] at hpr_t2; omega
          · rw [← h1, ← heu]; exact congrArg Prod.fst ho
        · have h111 : is111 G (w j) := by convert hw_int_111 j.val (by omega) (by omega)
          have hpr_adj : G.Adj (w j) (otherPrev G v y2v) := by rw [hjeq]; exact otherDart_adj G hy2v_adj
          have hpr_t2 : tLen G (w j) (otherPrev G v y2v) = 2 := by
            rw [hjeq, tLen_otherDart G hM.minDeg_ge_two (by have := hv211.1; omega) hy2v_adj, hy2v_t]
          have hsum := cntLen_sum_eq_deg hM (VB_subset_V3 G (hw_VB j))
          have hpos : 0 < cntLen G (w j) 2 :=
            Finset.card_pos.mpr ⟨otherPrev G v y2v, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpr_adj, hpr_t2⟩⟩
          have hdeg := h111.1; have hc1 := h111.2; omega
    let fu2 := f ⟨otherEnd G u y2u, hM.mem_sdiff_delSet_of_V3 hX
      ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two (by have := hu211.1; omega) hy2u_adj).1) h2u_out⟩
    let fv2 := f ⟨otherEnd G v y2v, hM.mem_sdiff_delSet_of_V3 hX
      ((mem_V3 G).mpr (tLen_spec G hM.minDeg_ge_two (by have := hv211.1; omega) hy2v_adj).1) h2v_out⟩
    let Au := (nonAdjSet fu1).erase fu2
    let Av := (nonAdjSet fv1).erase fv2
    have hAu : 2 ≤ Au.card := by
      dsimp only [Au]; have h1 := card_nonAdjSet fu1; have h2 := card_erase_ge (A := nonAdjSet fu1) fu2; omega
    have hAv : 2 ≤ Av.card := by
      dsimp only [Av]; have h1 := card_nonAdjSet fv1; have h2 := card_erase_ge (A := nonAdjSet fv1) fv2; omega
    have h4 := strongPath_union_ge_four hMsp hAu
    obtain ⟨cv, hcvU, hcvA⟩ := fin5_inter_nonempty (by omega : 6 ≤ (Au.biUnion M).card + Av.card)
    obtain ⟨cu, hcuA, hcvM⟩ := Finset.mem_biUnion.mp hcvU
    obtain ⟨hcu_ne, hcu1⟩ := Finset.mem_erase.mp hcuA
    obtain ⟨hcv_ne, hcv1⟩ := Finset.mem_erase.mp hcvA
    exact hfinish cu cv hcu1 hcv1 hcvM (fun h => absurd h h2uv) (fun _ => hcu_ne) (fun _ => hcv_ne)

/-! ### Part 4: Type-B Components, Active Trees, Dart Counting, and Tree Extension Theorems -/

/-- The Type-B component of a vertex `u` in `graphB G hM`. -/
noncomputable def compB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) (u : V) : Finset V :=
  (VB G).filter (fun v => (graphB G hM).Reachable u v)

lemma mem_compB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u v : V} :
    v ∈ compB G hM u ↔ v ∈ VB G ∧ (graphB G hM).Reachable u v := by
  simp [compB]

lemma compB_subset_VB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) (u : V) :
    compB G hM u ⊆ VB G :=
  Finset.filter_subset _ _

lemma self_mem_compB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u : V} (hu : u ∈ VB G) :
    u ∈ compB G hM u :=
  (mem_compB hM).mpr ⟨hu, SimpleGraph.Reachable.refl u⟩

lemma compB_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u v : V}
    (hv : v ∈ compB G hM u) : compB G hM v = compB G hM u := by
  have hru := ((mem_compB hM).mp hv).2
  ext x
  simp only [mem_compB]
  exact ⟨fun ⟨hx, hvx⟩ => ⟨hx, hru.trans hvx⟩, fun ⟨hx, hux⟩ => ⟨hx, hru.symm.trans hux⟩⟩

lemma compB_disjoint_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {u v : V}
    (hne : compB G hM u ≠ compB G hM v) : Disjoint (compB G hM u) (compB G hM v) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  exact hne ((compB_eq_of_mem hM hxu).symm.trans (compB_eq_of_mem hM hxv))

/-- A vertex `u ∈ VB G` belongs to an active Type-B tree if its `graphB`-component contains a
(necessarily unique, by Claim B2) `(2, 1, 1)`-vertex. -/
def isActiveB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) (u : V) : Prop :=
  u ∈ VB G ∧ ∃ r ∈ compB G hM u, is211 G r

/-- A `1`-thread dart `(w, y)` from `w ∈ V3 G` is **heavy** if its other endpoint lies in an
active Type-B tree `T` (so in particular `w ∉ VB G` when `(w, y)` exits `T`). -/
def isHeavyDart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) (w y : V) : Prop :=
  G.Adj w y ∧ tLen G w y = 1 ∧ isActiveB G hM (otherEnd G w y)

/-- A vertex `v` is a **semi-bad `(2, 1, 0)`-vertex** if it has type `(2, 1, 0)` and its unique
`1`-thread is heavy. -/
def isSemiBad210 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) (v : V) : Prop :=
  is210 G v ∧ ∃ y, isHeavyDart G hM v y

/-- Walk support helper: membership in `p.append q`. -/
lemma walk_mem_support_append {V : Type*} {H : SimpleGraph V} {u v w x : V}
    {p : H.Walk u v} {q : H.Walk v w} (hx : x ∈ (p.append q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil => exact Or.inr hx
  | cons _ _ ih =>
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl (Or.inl rfl)
    · rcases ih hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- Walk support helper: `p.toPath.1.support ⊆ p.support`. -/
lemma walk_mem_support_toPath {V : Type*} [DecidableEq V] {H : SimpleGraph V} {u v x : V}
    (p : H.Walk u v) (hx : x ∈ p.toPath.1.support) : x ∈ p.support :=
  p.support_toPath_subset_support hx

/-- Walk support helper: `(p.takeUntil z hz).support ⊆ p.support`. -/
lemma walk_mem_support_takeUntil {V : Type*} [DecidableEq V] {H : SimpleGraph V} {u v z x : V}
    (p : H.Walk u v) (hz : z ∈ p.support) (hx : x ∈ (p.takeUntil z hz).support) : x ∈ p.support :=
  (p.support_takeUntil_prefix_support hz).subset hx

/-- Reachability inside a subset `S ⊆ V` of `graphB G hM`. -/
def ReachInB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : MinC5 G) (S : Finset V) (u v : V) : Prop :=
  ∃ p : (graphB G hM).Walk u v, ∀ x ∈ p.support, x ∈ S

lemma reachInB_refl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} {u : V} (hu : u ∈ S) :
    ReachInB G hM S u u :=
  ⟨Walk.nil, fun x hx => by simp at hx; rwa [hx]⟩

lemma reachInB_symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} {u v : V}
    (h : ReachInB G hM S u v) : ReachInB G hM S v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun x hx => hp x (by simpa using hx)⟩

lemma reachInB_trans {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} {u v w : V}
    (h1 : ReachInB G hM S u v) (h2 : ReachInB G hM S v w) : ReachInB G hM S u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, fun x hx => ?_⟩
  rcases walk_mem_support_append hx with h | h
  · exact hp x h
  · exact hq x h

/-- In a tree (`graphB_isAcyclic`), the branches off a vertex `u₀ ∈ S` into `S \ {u₀}` are
pairwise disjoint! -/
lemma reachInB_branches_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {S : Finset V} {u₀ w₁ w₂ : V}
    (h1 : (graphB G hM).Adj u₀ w₁) (h2 : (graphB G hM).Adj u₀ w₂) (hne : w₁ ≠ w₂) :
    Disjoint ((S.erase u₀).filter (ReachInB G hM (S.erase u₀) w₁))
             ((S.erase u₀).filter (ReachInB G hM (S.erase u₀) w₂)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨p1, hp1⟩ := (Finset.mem_filter.mp hx1).2
  obtain ⟨p2, hp2⟩ := (Finset.mem_filter.mp hx2).2
  let q := (p1.append p2.reverse).toPath
  have hq_sup : ∀ z ∈ q.1.support, z ∈ S.erase u₀ := fun z hz => by
    have hz' := walk_mem_support_toPath _ hz
    rcases walk_mem_support_append hz' with h | h
    · exact hp1 z h
    · exact hp2 z (by simpa using h)
  have hu0_not : u₀ ∉ q.1.support := fun h => (Finset.mem_erase.mp (hq_sup u₀ h)).1 rfl
  -- Form cycle u₀ -> w₁ --q--> w₂ -> u₀ of length ≥ 3 in graphB G hM!
  let cyc : (graphB G hM).Walk u₀ u₀ := Walk.cons h1 (q.1.concat h2.symm)
  have hq_len : 1 ≤ q.1.length := by
    by_contra h0; exact hne (Walk.eq_of_length_eq_zero (p := q.1) (by omega))
  have hcyc_len : 3 ≤ cyc.length := by
    have h1 : cyc.length = q.1.length + 2 := by simp [cyc]
    omega
  have hcyc_sup : cyc.support = u₀ :: (q.1.support ++ [u₀]) := by simp [cyc]
  have htail_nd : cyc.support.tail.Nodup := by
    rw [hcyc_sup, List.tail_cons, List.nodup_append]
    refine ⟨q.2.support_nodup, List.nodup_singleton u₀, fun z hz z' hz' => ?_⟩
    rw [List.mem_singleton] at hz'; subst hz'
    exact fun h => hu0_not (h ▸ hz)
  have hcyc_ne : cyc ≠ Walk.nil := fun h => by rw [h] at hcyc_len; simp at hcyc_len
  have hcyc_trail : cyc.IsTrail := by
    have hedges_get : ∀ {a b : V} (r : (graphB G hM).Walk a b) (k : ℕ) (hk : k < r.length),
        r.edges[k]'(by rw [Walk.length_edges]; exact hk) = s(r.getVert k, r.getVert (k + 1)) := by
      intro a b r; induction r with
      | nil => intro k hk; simp at hk
      | cons _ _ ih => intro k hk; cases k with | zero => simp | succ k => simpa using ih k (by simpa using hk)
    rw [Walk.isTrail_def, List.nodup_iff_injective_getElem]
    intro a b hab
    have ha_lt : a.val < cyc.length := Walk.length_edges cyc ▸ a.isLt
    have hb_lt : b.val < cyc.length := Walk.length_edges cyc ▸ b.isLt
    have hab' : s(cyc.getVert a.val, cyc.getVert (a.val + 1)) = s(cyc.getVert b.val, cyc.getVert (b.val + 1)) :=
      (hedges_get cyc a.val ha_lt).symm.trans (hab.trans (hedges_get cyc b.val hb_lt))
    rw [Sym2.eq_iff] at hab'
    have htl : cyc.support.tail.length = cyc.length := by rw [List.length_tail, Walk.length_support]; omega
    have hgt : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ cyc.length),
        cyc.support.tail[k - 1]'(by omega) = cyc.getVert k := fun k hk1 hkl => by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert cyc]; congr 1; omega
    have hinj : ∀ k₁ k₂, 1 ≤ k₁ → k₁ ≤ cyc.length → 1 ≤ k₂ → k₂ ≤ cyc.length →
        cyc.getVert k₁ = cyc.getVert k₂ → k₁ = k₂ := fun k₁ k₂ h1 h1' h2 h2' heq => by
      have hidx : (⟨k₁ - 1, by omega⟩ : Fin cyc.support.tail.length) = ⟨k₂ - 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp htail_nd)
          ((hgt k₁ h1 h1').trans (heq.trans (hgt k₂ h2 h2').symm))
      have hv := congrArg Fin.val hidx; dsimp at hv; omega
    rcases hab' with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by have := hinj (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) (by omega) h2; omega)
    · exfalso
      by_cases ha0 : a.val = 0
      · have h0 : cyc.getVert 0 = cyc.getVert cyc.length := by simp
        rw [ha0, h0] at h1
        have hbl := (hinj cyc.length (b.val + 1) (by omega) le_rfl (by omega) (by omega) h1).symm
        have h2' : cyc.getVert 1 = cyc.getVert b.val := by simpa [ha0] using h2
        have hb1 := (hinj 1 b.val le_rfl (by omega) (by omega) (by omega) h2').symm; omega
      · by_cases hb0 : b.val = 0
        · have h0 : cyc.getVert 0 = cyc.getVert cyc.length := by simp
          rw [hb0, h0] at h2
          have hal := hinj (a.val + 1) cyc.length (by omega) (by omega) (by omega) le_rfl h2
          have h1' : cyc.getVert a.val = cyc.getVert 1 := by simpa [hb0] using h1
          have ha1 := hinj a.val 1 (by omega) (by omega) le_rfl (by omega) h1'; omega
        · have h1' := hinj a.val (b.val + 1) (by omega) (by omega) (by omega) (by omega) h1
          have h2' := hinj (a.val + 1) b.val (by omega) (by omega) (by omega) (by omega) h2; omega
  exact graphB_isAcyclic hM cyc (by rw [Walk.isCycle_def]; exact ⟨hcyc_trail, hcyc_ne, htail_nd⟩)

/-- **Tree Dart Counting Lemma:** For any nonempty connected subset `T ⊆ VB G` in `graphB G hM`,
the number of internal `1`-thread darts inside `T` is exactly `2 * (T.card - 1)`. -/
lemma tree_internal_darts_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    (T : Finset V) (hTVB : T ⊆ VB G) (hTne : T.Nonempty)
    (hTconn : ∀ u ∈ T, ∀ v ∈ T, ReachInB G hM T u v) :
    ∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card =
      2 * (T.card - 1) := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hn1 : n ≤ 1
    · have hT1 : T.card = 1 := by have := Finset.card_pos.mpr hTne; omega
      have hn_eq : n = 1 := by omega
      rw [hn_eq]
      obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp hT1
      simp only [Finset.sum_singleton, Nat.sub_self, mul_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy ⟨_, hend⟩
      rw [Finset.mem_singleton] at hend
      exact hM.no_loop_thread (VB_subset_V3 G (hTVB (Finset.mem_singleton_self u₀)))
        ((G.mem_neighborFinset u₀ y).mp hy) hend
    · -- Pick a vertex u₀ ∈ T and split T \ {u₀} into its ReachInB branches off u₀!
      obtain ⟨u₀, hu₀⟩ := hTne
      let N_in := (G.neighborFinset u₀).filter (fun y => tLen G u₀ y = 1 ∧ otherEnd G u₀ y ∈ T)
      let branch : V → Finset V := fun y =>
        (T.erase u₀).filter (ReachInB G hM (T.erase u₀) (otherEnd G u₀ y))
      -- Helper: every vertex x ∈ T \ {u₀} lies in a UNIQUE branch y ∈ N_in!
      have hcov : T.erase u₀ = N_in.biUnion branch := by
        ext x
        simp only [Finset.mem_biUnion, branch, Finset.mem_filter]
        constructor
        · intro hx
          obtain ⟨hxne, hxT⟩ := Finset.mem_erase.mp hx
          obtain ⟨p, hp⟩ := hTconn u₀ hu₀ x hxT
          let q := p.toPath
          have hq_sup : ∀ z ∈ q.1.support, z ∈ T := fun z hz => hp z (walk_mem_support_toPath p hz)
          cases hq : q.1 with
          | nil => exact absurd rfl hxne.symm
          | @cons _ w _ huw r =>
            have hu₀_not_r : u₀ ∉ r.support := by
              have hnd := q.2.support_nodup
              rw [hq, Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1
            obtain ⟨_, _, y, huy, ht1, hyw⟩ := (graphB_adj_iff hM).mp huw
            have hy_in : y ∈ N_in := Finset.mem_filter.mpr
              ⟨(G.mem_neighborFinset u₀ y).mpr huy, ht1, by rw [hyw]; exact hq_sup w (by rw [hq]; simp)⟩
            refine ⟨y, hy_in, hx, ⟨r.copy hyw.symm rfl, fun z hz => ?_⟩⟩
            rw [Walk.support_copy] at hz
            refine Finset.mem_erase.mpr ⟨fun heq => hu₀_not_r (heq ▸ hz), hq_sup z (by rw [hq]; simp [hz])⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      have hdisj : (N_in : Set V).PairwiseDisjoint branch := by
        intro y₁ hy₁ y₂ hy₂ hne
        obtain ⟨h1nb, h1t, h1T⟩ := Finset.mem_filter.mp hy₁
        obtain ⟨h2nb, h2t, h2T⟩ := Finset.mem_filter.mp hy₂
        have hwne : otherEnd G u₀ y₁ ≠ otherEnd G u₀ y₂ := fun heq =>
          no_parallel_1threads_VB hM (hTVB hu₀) (hTVB h1T) ((G.mem_neighborFinset _ _).mp h1nb)
            ((G.mem_neighborFinset _ _).mp h2nb) hne h1t h2t rfl heq.symm
        exact reachInB_branches_disjoint hM
          ((graphB_adj_iff hM).mpr ⟨hTVB hu₀, hTVB h1T, y₁, (G.mem_neighborFinset _ _).mp h1nb, h1t, rfl⟩)
          ((graphB_adj_iff hM).mpr ⟨hTVB hu₀, hTVB h2T, y₂, (G.mem_neighborFinset _ _).mp h2nb, h2t, rfl⟩) hwne
      have hcard_split : T.card - 1 = ∑ y ∈ N_in, (branch y).card := by
        rw [← Finset.card_erase_of_mem hu₀, hcov, Finset.card_biUnion hdisj]
      -- Each branch y (for y ∈ N_in) is nonempty, connected, strictly smaller than T!
      have hbr_ne : ∀ y ∈ N_in, (branch y).Nonempty := fun y hy => by
        obtain ⟨hnb, _, hT⟩ := Finset.mem_filter.mp hy
        have hne : otherEnd G u₀ y ≠ u₀ := hM.no_loop_thread (VB_subset_V3 G (hTVB hu₀)) ((G.mem_neighborFinset _ _).mp hnb)
        exact ⟨otherEnd G u₀ y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hT⟩,
          reachInB_refl hM (Finset.mem_erase.mpr ⟨hne, hT⟩)⟩⟩
      have hbr_conn : ∀ y ∈ N_in, ∀ a ∈ branch y, ∀ b ∈ branch y, ReachInB G hM (branch y) a b := by
        intro y hy a ha b hb
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        obtain ⟨p, hp⟩ := reachInB_trans hM (reachInB_symm hM h1) h2
        refine ⟨p, fun z hz => Finset.mem_filter.mpr ⟨hp z hz, ?_⟩⟩
        exact reachInB_trans hM h1 ⟨p.takeUntil z hz, fun t ht => hp t (walk_mem_support_takeUntil p hz ht)⟩
      have hbr_lt : ∀ y ∈ N_in, (branch y).card < n := fun y hy => by
        rw [← hcard]
        calc (branch y).card ≤ (T.erase u₀).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = T.card - 1 := Finset.card_erase_of_mem hu₀
          _ < T.card := by have := Finset.card_pos.mpr ⟨u₀, hu₀⟩; omega
      -- For each y ∈ N_in and v ∈ branch y: darts from v into T are darts into branch y,
      -- PLUS exactly 1 dart returning to u₀ if v = otherEnd G u₀ y!
      have hbr_sum : ∀ y ∈ N_in,
          ∑ v ∈ branch y, ((G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z ∈ T)).card =
          (∑ v ∈ branch y, ((G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z ∈ branch y)).card) + 1 := by
        intro y hy
        obtain ⟨hynb, hyt1, hyT⟩ := Finset.mem_filter.mp hy
        have huy : G.Adj u₀ y := (G.mem_neighborFinset u₀ y).mp hynb
        let w := otherEnd G u₀ y
        have hw_mem : w ∈ branch y := by
          have hne : w ≠ u₀ := hM.no_loop_thread (VB_subset_V3 G (hTVB hu₀)) huy
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hyT⟩,
            reachInB_refl hM (Finset.mem_erase.mpr ⟨hne, hyT⟩)⟩
        have hterm : ∀ v ∈ branch y,
            ((G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z ∈ T)).card =
            ((G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z ∈ branch y)).card +
              if v = w then 1 else 0 := by
          intro v hv
          have hvT : v ∈ T := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2
          have hv_reach := (Finset.mem_filter.mp hv).2
          -- Any 1-thread from v into T either stays in branch y or hits u₀!
          have hsplit : (G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z ∈ T) =
              (G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z ∈ branch y) ∪
              (G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z = u₀) := by
            ext z
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hznb, hzt, hzT⟩
              by_cases hzu : otherEnd G v z = u₀
              · exact Or.inr ⟨hznb, hzt, hzu⟩
              · left
                refine ⟨hznb, hzt, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzu, hzT⟩, ?_⟩⟩
                have hadj : (graphB G hM).Adj v (otherEnd G v z) :=
                  (graphB_adj_iff hM).mpr ⟨hTVB hvT, hTVB hzT, z, (G.mem_neighborFinset v z).mp hznb, hzt, rfl⟩
                exact reachInB_trans hM hv_reach ⟨Walk.cons hadj Walk.nil, fun t ht => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at ht
                  rcases ht with h | h | h
                  · rw [h]; exact (Finset.mem_filter.mp hv).1
                  · rw [h]; exact Finset.mem_erase.mpr ⟨hzu, hzT⟩
                  · simp at h⟩
            · rintro (⟨hznb, hzt, hzb⟩ | ⟨hznb, hzt, hzu⟩)
              · exact ⟨hznb, hzt, (Finset.mem_erase.mp (Finset.mem_filter.mp hzb).1).2⟩
              · exact ⟨hznb, hzt, hzu.symm ▸ hu₀⟩
          have hd : Disjoint
              ((G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z ∈ branch y))
              ((G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z = u₀)) :=
            Finset.disjoint_left.mpr fun z h1 h2 => by
              have ha := (Finset.mem_filter.mp h1).2.2
              have hb := (Finset.mem_filter.mp h2).2.2
              rw [hb] at ha; exact (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1 rfl
          rw [hsplit, Finset.card_union_of_disjoint hd]
          congr 1
          by_cases hvw : v = w
          · rw [hvw]; simp only [↓reduceIte]
            have hset : (G.neighborFinset w).filter (fun z => tLen G w z = 1 ∧ otherEnd G w z = u₀) =
                {otherPrev G u₀ y} := by
              ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
              have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hTVB hu₀))) huy
              have hp_adj : G.Adj w (otherPrev G u₀ y) := otherDart_adj G huy
              have hp_t : tLen G w (otherPrev G u₀ y) = 1 := by
                rw [tLen_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hTVB hu₀))) huy, hyt1]
              have hp_end : otherEnd G w (otherPrev G u₀ y) = u₀ := congrArg Prod.fst ho
              constructor
              · rintro ⟨hznb, hzt, hzu⟩
                by_contra hne
                exact no_parallel_1threads_VB hM (hTVB hyT) (hTVB hu₀)
                  ((G.mem_neighborFinset w z).mp hznb) hp_adj hne hzt hp_t hzu hp_end
              · rintro rfl; exact ⟨(G.mem_neighborFinset w _).mpr hp_adj, hp_t, hp_end⟩
            rw [hset, Finset.card_singleton]
          · simp only [hvw, ↓reduceIte]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro z hz ⟨hzt, hzu⟩
            have hadj_vu : (graphB G hM).Adj u₀ v :=
              ((graphB_adj_iff hM).mpr ⟨hTVB hvT, hTVB hu₀, z, (G.mem_neighborFinset v z).mp hz, hzt, hzu⟩).symm
            have hadj_wu : (graphB G hM).Adj u₀ w :=
              (graphB_adj_iff hM).mpr ⟨hTVB hu₀, hTVB hyT, y, huy, hyt1, rfl⟩
            have hdisj_vw := reachInB_branches_disjoint (S := T) hM hadj_wu hadj_vu (Ne.symm hvw)
            exact Finset.disjoint_left.mp hdisj_vw hv
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, reachInB_refl hM (Finset.mem_filter.mp hv).1⟩)
        simp only [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', hw_mem, ↓reduceIte]
      -- Combine everything!
      have htotal : ∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card =
          N_in.card + ∑ y ∈ N_in, ∑ v ∈ branch y,
            ((G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z ∈ T)).card := by
        rw [← Finset.add_sum_erase _ _ hu₀, hcov, Finset.sum_biUnion hdisj]
      rw [htotal]
      have hsum_br : ∑ y ∈ N_in, ∑ v ∈ branch y,
            ((G.neighborFinset v).filter (fun z => tLen G v z = 1 ∧ otherEnd G v z ∈ T)).card =
          ∑ y ∈ N_in, (2 * ((branch y).card - 1) + 1) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hbr_sum y hy]
        have hsub : branch y ⊆ VB G := fun x hx => hTVB (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
        rw [ih (branch y).card (hbr_lt y hy) (branch y) hsub (hbr_ne y hy) (hbr_conn y hy) rfl]
      rw [hsum_br]
      have hcalc : N_in.card + ∑ y ∈ N_in, (2 * ((branch y).card - 1) + 1) =
          2 * ∑ y ∈ N_in, (branch y).card := by
        have hstep : ∑ y ∈ N_in, (2 * ((branch y).card - 1) + 1) + N_in.card =
            2 * ∑ y ∈ N_in, (branch y).card := by
          have hNc : N_in.card = ∑ _y ∈ N_in, (1 : ℕ) := by simp
          rw [hNc, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hpos : 1 ≤ (branch y).card := Finset.card_pos.mpr (hbr_ne y hy)
          omega
        omega
      rw [hcalc, ← hcard_split, ← hcard]

/-- **Hanging `(1, 1, 1)`-Subtree Colouring Lemma:**
Any connected subset `S ⊆ VB G` consisting solely of `(1, 1, 1)`-vertices, rooted at `u₀ ∈ S`
with a designated parent dart `y₀` leaving `S` (`otherEnd G u₀ y₀ ∉ S`), admits a colouring
`c : V → Fin 5` satisfying all internal `1`-threads in `S` and all external `1`-threads leaving
`S` (assigned colours `extCol`) EXCEPT the parent dart `(u₀, y₀)`. -/
theorem exists_coloring_111_subtree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    (S : Finset V) (hS111 : ∀ v ∈ S, is111 G v)
    (u₀ : V) (hu₀ : u₀ ∈ S)
    (hSconn : ∀ v ∈ S, ReachInB G hM S u₀ v)
    (y₀ : V) (hy₀_adj : G.Adj u₀ y₀) (hy₀_out : otherEnd G u₀ y₀ ∉ S)
    (extCol : V → V → Fin 5) :
    ∃ c : V → Fin 5,
      (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∈ S →
        ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
      (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∉ S → (v, y) ≠ (u₀, y₀) →
        ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S u₀ y₀ with
  | ind n ih =>
    have hSVB' : S ⊆ VB G := fun v hv => (mem_VB G).mpr (Or.inr (hS111 v hv))
    have hall1 : ∀ v ∈ S, ∀ y, G.Adj v y → tLen G v y = 1 := fun v hv y hy => by
      have h111 := hS111 v hv
      have hsum := cntLen_sum_eq_deg hM (VB_subset_V3 G (hSVB' hv))
      have hge1 := tLen_ne_zero_of_mem_VB hM (hSVB' hv) hy
      have hle2 := hM.tLen_le_two (VB_subset_V3 G (hSVB' hv)) hy
      by_contra hne1
      have ht2 : tLen G v y = 2 := by omega
      have hpos : 0 < cntLen G v 2 :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, ht2⟩⟩
      have := h111.1; have := h111.2; omega
    -- Extract the 2 other darts y₁, y₂ of u₀ besides y₀!
    have hrem : ((G.neighborFinset u₀).erase y₀).card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u₀ y₀).mpr hy₀_adj),
        G.card_neighborFinset_eq_degree, (hS111 u₀ hu₀).1]
    obtain ⟨y₁, y₂, hne12, hy12_eq⟩ := Finset.card_eq_two.mp hrem
    have hy1_er : y₁ ∈ (G.neighborFinset u₀).erase y₀ := by rw [hy12_eq]; simp
    have hy2_er : y₂ ∈ (G.neighborFinset u₀).erase y₀ := by rw [hy12_eq]; simp
    have hy1_adj : G.Adj u₀ y₁ := (G.mem_neighborFinset u₀ y₁).mp (Finset.mem_of_mem_erase hy1_er)
    have hy2_adj : G.Adj u₀ y₂ := (G.mem_neighborFinset u₀ y₂).mp (Finset.mem_of_mem_erase hy2_er)
    have hy1_ne0 : y₁ ≠ y₀ := (Finset.mem_erase.mp hy1_er).1
    have hy2_ne0 : y₂ ≠ y₀ := (Finset.mem_erase.mp hy2_er).1
    have hu0_all : ∀ y, G.Adj u₀ y → y = y₀ ∨ y = y₁ ∨ y = y₂ := fun y hy => by
      by_cases h0 : y = y₀
      · exact Or.inl h0
      · have : y ∈ (G.neighborFinset u₀).erase y₀ := Finset.mem_erase.mpr ⟨h0, (G.mem_neighborFinset u₀ y).mpr hy⟩
        rw [hy12_eq, Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr this
    -- Define the two candidate subtrees S₁, S₂ in S \ {u₀}
    let mkBranch : V → Finset V := fun y =>
      if otherEnd G u₀ y ∈ S then
        (S.erase u₀).filter (ReachInB G hM (S.erase u₀) (otherEnd G u₀ y))
      else ∅
    let S₁ := mkBranch y₁
    let S₂ := mkBranch y₂
    have hS12_disj : Disjoint S₁ S₂ := by
      dsimp only [S₁, S₂, mkBranch]
      split_ifs with h1 h2
      · have hwne : otherEnd G u₀ y₁ ≠ otherEnd G u₀ y₂ := fun heq =>
          no_parallel_1threads_VB hM (hSVB' hu₀) (hSVB' h1) hy1_adj hy2_adj hne12
            (hall1 u₀ hu₀ y₁ hy1_adj) (hall1 u₀ hu₀ y₂ hy2_adj) rfl heq.symm
        exact reachInB_branches_disjoint hM
          ((graphB_adj_iff hM).mpr ⟨hSVB' hu₀, hSVB' h1, y₁, hy1_adj, hall1 u₀ hu₀ y₁ hy1_adj, rfl⟩)
          ((graphB_adj_iff hM).mpr ⟨hSVB' hu₀, hSVB' h2, y₂, hy2_adj, hall1 u₀ hu₀ y₂ hy2_adj, rfl⟩) hwne
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    have hcov : S.erase u₀ = S₁ ∪ S₂ := by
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
          obtain ⟨_, _, y, huy, _, hyw⟩ := (graphB_adj_iff hM).mp huw
          have hwS : w ∈ S := hq_sup w (by rw [hq]; simp)
          have hreach : ReachInB G hM (S.erase u₀) (otherEnd G u₀ y) x :=
            ⟨r.copy hyw.symm rfl, fun z hz => by
              rw [Walk.support_copy] at hz
              exact Finset.mem_erase.mpr ⟨fun heq => hu0_not (heq ▸ hz), hq_sup z (by rw [hq]; simp [hz])⟩⟩
          rcases hu0_all y huy with rfl | rfl | rfl
          · exact absurd (hyw ▸ hwS) hy₀_out
          · exact Finset.mem_union_left S₂ (by simp [S₁, mkBranch, hyw ▸ hwS, hx, hreach])
          · exact Finset.mem_union_right S₁ (by simp [S₂, mkBranch, hyw ▸ hwS, hx, hreach])
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · dsimp only [S₁, mkBranch] at h; split_ifs at h; exact (Finset.mem_filter.mp h).1; simp at h
        · dsimp only [S₂, mkBranch] at h; split_ifs at h; exact (Finset.mem_filter.mp h).1; simp at h
    -- Solve each branch y ∈ {y₁, y₂}: produces a single colour `a_y` constraining u₀ AND a colouring `c_y` on mkBranch y!
    have hsolve_br : ∀ (y : V) (hy_adj : G.Adj u₀ y) (hy_ne0 : y ≠ y₀),
        ∃ (a : Fin 5) (cb : V → Fin 5),
          (otherEnd G u₀ y ∈ S → cb (otherEnd G u₀ y) = a) ∧
          (otherEnd G u₀ y ∉ S → extCol u₀ y = a) ∧
          (∀ v ∈ mkBranch y, ∀ z, G.Adj v z → otherEnd G v z ∈ mkBranch y →
            ¬ (cycleGraph 5).Adj (cb v) (cb (otherEnd G v z))) ∧
          (∀ v ∈ mkBranch y, ∀ z, G.Adj v z → otherEnd G v z ∉ mkBranch y → otherEnd G v z ≠ u₀ →
            ¬ (cycleGraph 5).Adj (cb v) (extCol v z)) ∧
          (∀ v ∈ mkBranch y, ∀ z, G.Adj v z → otherEnd G v z = u₀ → v = otherEnd G u₀ y) := by
      intro y hy_adj hy_ne0
      by_cases hin : otherEnd G u₀ y ∈ S
      · let B_y := mkBranch y
        have hBy_eq : B_y = (S.erase u₀).filter (ReachInB G hM (S.erase u₀) (otherEnd G u₀ y)) := by
          simp [B_y, mkBranch, hin]
        have hBy_sub : B_y ⊆ S := fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp (hBy_eq ▸ hx)).1).2
        have hu0_notB : u₀ ∉ B_y := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hBy_eq ▸ h)).1).1 rfl
        have hBy_lt : B_y.card < n := by
          rw [← hcard]
          calc B_y.card ≤ (S.erase u₀).card := Finset.card_le_card (by rw [hBy_eq]; exact Finset.filter_subset _ _)
            _ = S.card - 1 := Finset.card_erase_of_mem hu₀
            _ < S.card := by have := Finset.card_pos.mpr ⟨u₀, hu₀⟩; omega
        let w := otherEnd G u₀ y
        have hw_ne : w ≠ u₀ := hM.no_loop_thread (VB_subset_V3 G (hSVB' hu₀)) hy_adj
        have hw_B : w ∈ B_y := by
          rw [hBy_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne, hin⟩,
            reachInB_refl hM (Finset.mem_erase.mpr ⟨hw_ne, hin⟩)⟩
        have hBy_conn : ∀ v ∈ B_y, ReachInB G hM B_y w v := fun v hv => by
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (hBy_eq ▸ hv)).2
          refine ⟨p, fun z hz => by
            rw [hBy_eq]; exact Finset.mem_filter.mpr ⟨hp z hz,
              ⟨p.takeUntil z hz, fun t ht => hp t (walk_mem_support_takeUntil p hz ht)⟩⟩⟩
        let yp := otherPrev G u₀ y
        have hyp_adj : G.Adj w yp := otherDart_adj G hy_adj
        have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB' hu₀))) hy_adj
        have hyp_end : otherEnd G w yp = u₀ := congrArg Prod.fst ho
        have hyp_out : otherEnd G w yp ∉ B_y := hyp_end.symm ▸ hu0_notB
        obtain ⟨cb, hcb_int, hcb_ext⟩ := ih B_y.card hBy_lt B_y (fun v hv => hS111 v (hBy_sub hv))
          w hw_B hBy_conn yp hyp_adj hyp_out rfl
        have huniq_u0 : ∀ v ∈ B_y, ∀ z, G.Adj v z → otherEnd G v z = u₀ → v = w := by
          intro v hv z hvz hzu
          by_contra hvw
          have hadj_vu : (graphB G hM).Adj u₀ v :=
            ((graphB_adj_iff hM).mpr ⟨hSVB' (hBy_sub hv), hSVB' hu₀, z, hvz, hall1 v (hBy_sub hv) z hvz, hzu⟩).symm
          have hadj_wu : (graphB G hM).Adj u₀ w :=
            (graphB_adj_iff hM).mpr ⟨hSVB' hu₀, hSVB' hin, y, hy_adj, hall1 u₀ hu₀ y hy_adj, rfl⟩
          have hd := reachInB_branches_disjoint (S := S) hM hadj_wu hadj_vu (Ne.symm hvw)
          exact Finset.disjoint_left.mp hd (hBy_eq ▸ hv)
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hBy_eq ▸ hv)).1,
              reachInB_refl hM (Finset.mem_filter.mp (hBy_eq ▸ hv)).1⟩)
        refine ⟨cb w, cb, fun _ => rfl, fun h => absurd hin h, hcb_int, ?_, huniq_u0⟩
        intro v hv z hvz hnotB hneu0
        refine hcb_ext v hv z hvz hnotB ?_
        intro heq
        have h1 : v = w := congrArg Prod.fst heq
        have h2 : z = yp := congrArg Prod.snd heq
        subst h1; subst h2; exact hneu0 hyp_end
      · refine ⟨extCol u₀ y, fun _ => 0, fun h => absurd h hin, fun _ => rfl, ?_, ?_, ?_⟩ <;>
          (intro v hv; simp [mkBranch, hin] at hv)
    obtain ⟨a₁, c₁, hc1_in, hc1_out, hc1_int, hc1_ext, hc1_u0⟩ := hsolve_br y₁ hy1_adj hy1_ne0
    obtain ⟨a₂, c₂, hc2_in, hc2_out, hc2_int, hc2_ext, hc2_u0⟩ := hsolve_br y₂ hy2_adj hy2_ne0
    have hpos12 : 0 < (nonAdjSet a₁ ∩ nonAdjSet a₂).card := by
      have := card_inter_nonAdj_ge_one a₁ a₂; omega
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hpos12
    obtain ⟨hc₀1, hc₀2⟩ := Finset.mem_inter.mp hc₀
    rw [mem_nonAdjSet] at hc₀1 hc₀2
    let c : V → Fin 5 := fun v => if v = u₀ then c₀ else if v ∈ S₁ then c₁ v else c₂ v
    -- Helper: any 1-thread from v ∈ S₁ into S stays in S₁ ∪ {u₀} (cannot cross to S₂)!
    have hstay : ∀ (y : V) (v : V), v ∈ mkBranch y → ∀ z, G.Adj v z → otherEnd G v z ∈ S →
        otherEnd G v z ≠ u₀ → otherEnd G v z ∈ mkBranch y := by
      intro y v hv z hvz hzS hneu0
      dsimp only [mkBranch] at hv ⊢
      split_ifs at hv ⊢ with hin
      · obtain ⟨hv_er, hv_r⟩ := Finset.mem_filter.mp hv
        have hz_er : otherEnd G v z ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨hneu0, hzS⟩
        have hadj : (graphB G hM).Adj v (otherEnd G v z) :=
          (graphB_adj_iff hM).mpr ⟨hSVB' (Finset.mem_erase.mp hv_er).2, hSVB' hzS, z, hvz, hall1 v (Finset.mem_erase.mp hv_er).2 z hvz, rfl⟩
        exact Finset.mem_filter.mpr ⟨hz_er, reachInB_trans hM hv_r ⟨Walk.cons hadj Walk.nil, fun t ht => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at ht
          rcases ht with h | h | h
          · rw [h]; exact hv_er
          · rw [h]; exact hz_er
          · simp at h⟩⟩
      · simp at hv
    refine ⟨c, ?_, ?_⟩
    · intro v hv y hvy hend
      by_cases hvu : v = u₀
      · subst hvu
        have hne_end : otherEnd G v y ≠ v := hM.no_loop_thread (VB_subset_V3 G (hSVB' hu₀)) hvy
        rcases hu0_all y hvy with rfl | rfl | rfl
        · exact absurd hend hy₀_out
        · have hmem1 : otherEnd G v y ∈ S₁ := by
            simp only [S₁, mkBranch, hend, ↓reduceIte, Finset.mem_filter]
            exact ⟨Finset.mem_erase.mpr ⟨hne_end, hend⟩, reachInB_refl hM (Finset.mem_erase.mpr ⟨hne_end, hend⟩)⟩
          simp only [c, ↓reduceIte, hne_end, hmem1, hc1_in hend]
          exact fun h => hc₀1 h.symm
        · have hmem2 : otherEnd G v y ∈ S₂ := by
            simp only [S₂, mkBranch, hend, ↓reduceIte, Finset.mem_filter]
            exact ⟨Finset.mem_erase.mpr ⟨hne_end, hend⟩, reachInB_refl hM (Finset.mem_erase.mpr ⟨hne_end, hend⟩)⟩
          have hnot1 : otherEnd G v y ∉ S₁ := Finset.disjoint_right.mp hS12_disj hmem2
          simp only [c, ↓reduceIte, hne_end, hnot1, hc2_in hend]
          exact fun h => hc₀2 h.symm
      · have hv_er : v ∈ S₁ ∪ S₂ := by rw [← hcov]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
        rcases Finset.mem_union.mp hv_er with hv1 | hv2
        · by_cases heu : otherEnd G v y = u₀
          · have hvw : v = otherEnd G u₀ y₁ := hc1_u0 v hv1 y hvy heu
            have hin1 : otherEnd G u₀ y₁ ∈ S := hvw ▸ hv
            simp only [c, hvu, hv1, heu, ↓reduceIte]
            rw [hvw, hc1_in hin1]
            exact hc₀1
          · have hmem1 : otherEnd G v y ∈ S₁ := hstay y₁ v hv1 y hvy hend heu
            simp only [c, hvu, hv1, heu, hmem1, ↓reduceIte]
            exact hc1_int v hv1 y hvy hmem1
        · have hv_not1 : v ∉ S₁ := Finset.disjoint_right.mp hS12_disj hv2
          by_cases heu : otherEnd G v y = u₀
          · have hvw : v = otherEnd G u₀ y₂ := hc2_u0 v hv2 y hvy heu
            have hin2 : otherEnd G u₀ y₂ ∈ S := hvw ▸ hv
            simp only [c, hvu, hv_not1, heu, ↓reduceIte]
            rw [hvw, hc2_in hin2]
            exact hc₀2
          · have hmem2 : otherEnd G v y ∈ S₂ := hstay y₂ v hv2 y hvy hend heu
            have hnot1 : otherEnd G v y ∉ S₁ := Finset.disjoint_right.mp hS12_disj hmem2
            simp only [c, hvu, hv_not1, heu, hnot1, ↓reduceIte]
            exact hc2_int v hv2 y hvy hmem2
    · intro v hv y hvy hout hne_pair
      by_cases hvu : v = u₀
      · subst hvu
        simp only [c, ↓reduceIte]
        rcases hu0_all y hvy with rfl | rfl | rfl
        · exact absurd rfl hne_pair
        · rw [hc1_out hout]; exact fun h => hc₀1 h.symm
        · rw [hc2_out hout]; exact fun h => hc₀2 h.symm
      · have hv_er : v ∈ S₁ ∪ S₂ := by rw [← hcov]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
        have heu : otherEnd G v y ≠ u₀ := fun h => hout (h.symm ▸ hu₀)
        rcases Finset.mem_union.mp hv_er with hv1 | hv2
        · have hnot1 : otherEnd G v y ∉ S₁ := fun h => by
            dsimp only [S₁, mkBranch] at h; split_ifs at h
            · exact hout (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
            · simp at h
          simp only [c, hvu, hv1, ↓reduceIte]
          exact hc1_ext v hv1 y hvy hnot1 heu
        · have hv_not1 : v ∉ S₁ := Finset.disjoint_right.mp hS12_disj hv2
          have hnot2 : otherEnd G v y ∉ S₂ := fun h => by
            dsimp only [S₂, mkBranch] at h; split_ifs at h
            · exact hout (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
            · simp at h
          simp only [c, hvu, hv_not1, ↓reduceIte]
          exact hc2_ext v hv2 y hvy hnot2 heu

/-- **Single-Exit `(1, 1, 1)`-Subtree Transfer Theorem (`exists_strongPath_branch`):**
Given a connected `(1, 1, 1)`-subtree `S ⊆ VB G` with root `u₀ ∈ S`, parent dart `(u₀, y₀)`
leaving `S`, and a designated exit dart `(u_e, y_e)` (`u_e ∈ S`, `otherEnd G u_e y_e ∉ S`,
`(u_e, y_e) ≠ (u₀, y₀)`), there exists a **`StrongPath` transfer matrix `M`** such that for any
parent colour `a : Fin 5` and any exit-target colour `b ∈ M a`, there exists a colouring `c` of `S`
compatible with `a` at `(u₀, y₀)`, `b` at `(u_e, y_e)`, all internal `1`-threads of `S`, and
`extCol` on every other leaving `1`-thread of `S`. -/
theorem exists_strongPath_branch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    (S : Finset V) (hS111 : ∀ v ∈ S, is111 G v)
    (u₀ : V) (hu₀ : u₀ ∈ S)
    (hSconn : ∀ v ∈ S, ReachInB G hM S u₀ v)
    (y₀ : V) (hy₀_adj : G.Adj u₀ y₀) (hy₀_out : otherEnd G u₀ y₀ ∉ S)
    (u_e y_e : V) (hu_e : u_e ∈ S) (hy_e_adj : G.Adj u_e y_e) (hy_e_out : otherEnd G u_e y_e ∉ S)
    (hne_ex : (u_e, y_e) ≠ (u₀, y₀))
    (extCol : V → V → Fin 5) :
    ∃ M : Fin 5 → Finset (Fin 5), StrongPath M ∧
      ∀ a b : Fin 5, b ∈ M a →
        ∃ c : V → Fin 5,
          ¬ (cycleGraph 5).Adj a (c u₀) ∧
          ¬ (cycleGraph 5).Adj (c u_e) b ∧
          (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∈ S →
            ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
          (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∉ S →
            (v, y) ≠ (u₀, y₀) → (v, y) ≠ (u_e, y_e) →
            ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S u₀ y₀ with
  | ind n ih =>
    have hSVB : S ⊆ VB G := fun v hv => (mem_VB G).mpr (Or.inr (hS111 v hv))
    have hall1 : ∀ v ∈ S, ∀ y, G.Adj v y → tLen G v y = 1 := fun v hv y hy => by
      have h111 := hS111 v hv
      have hsum := cntLen_sum_eq_deg hM (VB_subset_V3 G (hSVB hv))
      have hge1 := tLen_ne_zero_of_mem_VB hM (hSVB hv) hy
      have hle2 := hM.tLen_le_two (VB_subset_V3 G (hSVB hv)) hy
      by_contra hne1
      have ht2 : tLen G v y = 2 := by omega
      have hpos : 0 < cntLen G v 2 :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hy, ht2⟩⟩
      have := h111.1; have := h111.2; omega
    -- Extract the 2 other darts y₁, y₂ of u₀ besides y₀!
    have hrem : ((G.neighborFinset u₀).erase y₀).card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u₀ y₀).mpr hy₀_adj),
        G.card_neighborFinset_eq_degree, (hS111 u₀ hu₀).1]
    obtain ⟨y₁, y₂, hne12, hy12_eq⟩ := Finset.card_eq_two.mp hrem
    have hy1_er : y₁ ∈ (G.neighborFinset u₀).erase y₀ := by rw [hy12_eq]; simp
    have hy2_er : y₂ ∈ (G.neighborFinset u₀).erase y₀ := by rw [hy12_eq]; simp
    have hy1_adj : G.Adj u₀ y₁ := (G.mem_neighborFinset u₀ y₁).mp (Finset.mem_of_mem_erase hy1_er)
    have hy2_adj : G.Adj u₀ y₂ := (G.mem_neighborFinset u₀ y₂).mp (Finset.mem_of_mem_erase hy2_er)
    have hy1_ne0 : y₁ ≠ y₀ := (Finset.mem_erase.mp hy1_er).1
    have hy2_ne0 : y₂ ≠ y₀ := (Finset.mem_erase.mp hy2_er).1
    have hu0_all : ∀ y, G.Adj u₀ y → y = y₀ ∨ y = y₁ ∨ y = y₂ := fun y hy => by
      by_cases h0 : y = y₀
      · exact Or.inl h0
      · have : y ∈ (G.neighborFinset u₀).erase y₀ := Finset.mem_erase.mpr ⟨h0, (G.mem_neighborFinset u₀ y).mpr hy⟩
        rw [hy12_eq, Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr this
    let mkBranch : V → Finset V := fun y =>
      if otherEnd G u₀ y ∈ S then
        (S.erase u₀).filter (ReachInB G hM (S.erase u₀) (otherEnd G u₀ y))
      else ∅
    have hbr_disj : Disjoint (mkBranch y₁) (mkBranch y₂) := by
      dsimp only [mkBranch]
      split_ifs with h1 h2
      · have hwne : otherEnd G u₀ y₁ ≠ otherEnd G u₀ y₂ := fun heq =>
          no_parallel_1threads_VB hM (hSVB hu₀) (hSVB h1) hy1_adj hy2_adj hne12
            (hall1 u₀ hu₀ y₁ hy1_adj) (hall1 u₀ hu₀ y₂ hy2_adj) rfl heq.symm
        exact reachInB_branches_disjoint hM
          ((graphB_adj_iff hM).mpr ⟨hSVB hu₀, hSVB h1, y₁, hy1_adj, hall1 u₀ hu₀ y₁ hy1_adj, rfl⟩)
          ((graphB_adj_iff hM).mpr ⟨hSVB hu₀, hSVB h2, y₂, hy2_adj, hall1 u₀ hu₀ y₂ hy2_adj, rfl⟩) hwne
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    have hcov : S.erase u₀ = mkBranch y₁ ∪ mkBranch y₂ := by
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
          obtain ⟨_, _, y, huy, _, hyw⟩ := (graphB_adj_iff hM).mp huw
          have hwS : w ∈ S := hq_sup w (by rw [hq]; simp)
          have hreach : ReachInB G hM (S.erase u₀) (otherEnd G u₀ y) x :=
            ⟨r.copy hyw.symm rfl, fun z hz => by
              rw [Walk.support_copy] at hz
              exact Finset.mem_erase.mpr ⟨fun heq => hu0_not (heq ▸ hz), hq_sup z (by rw [hq]; simp [hz])⟩⟩
          rcases hu0_all y huy with rfl | rfl | rfl
          · exact absurd (hyw ▸ hwS) hy₀_out
          · exact Finset.mem_union_left _ (by simp [mkBranch, hyw ▸ hwS, hx, hreach])
          · exact Finset.mem_union_right _ (by simp [mkBranch, hyw ▸ hwS, hx, hreach])
      · intro hx
        rcases Finset.mem_union.mp hx with h | h <;>
          (dsimp only [mkBranch] at h; split_ifs at h; exact (Finset.mem_filter.mp h).1; simp at h)
    have hstay : ∀ (y v : V), v ∈ mkBranch y → ∀ z, G.Adj v z → otherEnd G v z ∈ S →
        otherEnd G v z ≠ u₀ → otherEnd G v z ∈ mkBranch y := by
      intro y v hv z hvz hzS hneu0
      dsimp only [mkBranch] at hv ⊢
      split_ifs at hv ⊢ with hin
      · obtain ⟨hv_er, hv_r⟩ := Finset.mem_filter.mp hv
        have hz_er : otherEnd G v z ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨hneu0, hzS⟩
        have hadj : (graphB G hM).Adj v (otherEnd G v z) :=
          (graphB_adj_iff hM).mpr ⟨hSVB (Finset.mem_erase.mp hv_er).2, hSVB hzS, z, hvz, hall1 v (Finset.mem_erase.mp hv_er).2 z hvz, rfl⟩
        exact Finset.mem_filter.mpr ⟨hz_er, reachInB_trans hM hv_r ⟨Walk.cons hadj Walk.nil, fun t ht => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at ht
          rcases ht with h | h | h
          · rw [h]; exact hv_er
          · rw [h]; exact hz_er
          · simp at h⟩⟩
      · simp at hv
    -- Helper: solve a hanging branch `y` (not containing u_e) -> gives single colour `a_hang` + colouring `c_hang`!
    have hhang : ∀ (y : V), G.Adj u₀ y →
        ∃ (a : Fin 5) (cb : V → Fin 5),
          (otherEnd G u₀ y ∈ S → cb (otherEnd G u₀ y) = a) ∧
          (otherEnd G u₀ y ∉ S → extCol u₀ y = a) ∧
          (∀ v ∈ mkBranch y, ∀ z, G.Adj v z → otherEnd G v z ∈ mkBranch y →
            ¬ (cycleGraph 5).Adj (cb v) (cb (otherEnd G v z))) ∧
          (∀ v ∈ mkBranch y, ∀ z, G.Adj v z → otherEnd G v z ∉ mkBranch y → otherEnd G v z ≠ u₀ →
            ¬ (cycleGraph 5).Adj (cb v) (extCol v z)) ∧
          (∀ v ∈ mkBranch y, ∀ z, G.Adj v z → otherEnd G v z = u₀ → v = otherEnd G u₀ y) := by
      intro y hy_adj
      by_cases hin : otherEnd G u₀ y ∈ S
      · let B_y := mkBranch y
        have hBy_eq : B_y = (S.erase u₀).filter (ReachInB G hM (S.erase u₀) (otherEnd G u₀ y)) := by
          simp [B_y, mkBranch, hin]
        have hBy_sub : B_y ⊆ S := fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp (hBy_eq ▸ hx)).1).2
        have hu0_notB : u₀ ∉ B_y := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hBy_eq ▸ h)).1).1 rfl
        let w := otherEnd G u₀ y
        have hw_ne : w ≠ u₀ := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hy_adj
        have hw_B : w ∈ B_y := by
          rw [hBy_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne, hin⟩,
            reachInB_refl hM (Finset.mem_erase.mpr ⟨hw_ne, hin⟩)⟩
        have hBy_conn : ∀ v ∈ B_y, ReachInB G hM B_y w v := fun v hv => by
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (hBy_eq ▸ hv)).2
          refine ⟨p, fun z hz => by
            rw [hBy_eq]; exact Finset.mem_filter.mpr ⟨hp z hz,
              ⟨p.takeUntil z hz, fun t ht => hp t (walk_mem_support_takeUntil p hz ht)⟩⟩⟩
        let yp := otherPrev G u₀ y
        have hyp_adj : G.Adj w yp := otherDart_adj G hy_adj
        have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB hu₀))) hy_adj
        have hyp_end : otherEnd G w yp = u₀ := congrArg Prod.fst ho
        obtain ⟨cb, hcb_int, hcb_ext⟩ := exists_coloring_111_subtree hM B_y
          (fun v hv => hS111 v (hBy_sub hv)) w hw_B hBy_conn yp hyp_adj (hyp_end.symm ▸ hu0_notB) extCol
        have huniq_u0 : ∀ v ∈ B_y, ∀ z, G.Adj v z → otherEnd G v z = u₀ → v = w := by
          intro v hv z hvz hzu
          by_contra hvw
          have hadj_vu : (graphB G hM).Adj u₀ v :=
            ((graphB_adj_iff hM).mpr ⟨hSVB (hBy_sub hv), hSVB hu₀, z, hvz, hall1 v (hBy_sub hv) z hvz, hzu⟩).symm
          have hadj_wu : (graphB G hM).Adj u₀ w :=
            (graphB_adj_iff hM).mpr ⟨hSVB hu₀, hSVB hin, y, hy_adj, hall1 u₀ hu₀ y hy_adj, rfl⟩
          have hd := reachInB_branches_disjoint (S := S) hM hadj_wu hadj_vu (Ne.symm hvw)
          exact Finset.disjoint_left.mp hd (hBy_eq ▸ hv)
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hBy_eq ▸ hv)).1,
              reachInB_refl hM (Finset.mem_filter.mp (hBy_eq ▸ hv)).1⟩)
        refine ⟨cb w, cb, fun _ => rfl, fun h => absurd hin h, hcb_int, ?_, huniq_u0⟩
        intro v hv z hvz hnotB hneu0
        refine hcb_ext v hv z hvz hnotB fun heq => ?_
        have h1 : v = w := congrArg Prod.fst heq; have h2 : z = yp := congrArg Prod.snd heq
        subst h1; subst h2; exact hneu0 hyp_end
      · refine ⟨extCol u₀ y, fun _ => 0, fun h => absurd h hin, fun _ => rfl, ?_, ?_, ?_⟩ <;>
          (intro v hv; simp [mkBranch, hin] at hv)
    -- Unified helper: given exit side `ye_side ∈ {y₁, y₂}` and hanging side `yh_side` (the other of `{y₁, y₂}`):
    have hsplit_case : ∀ (ye_side yh_side : V),
        G.Adj u₀ ye_side → G.Adj u₀ yh_side → ye_side ≠ yh_side →
        (∀ y, G.Adj u₀ y → y = y₀ ∨ y = ye_side ∨ y = yh_side) →
        Disjoint (mkBranch ye_side) (mkBranch yh_side) →
        S.erase u₀ = mkBranch ye_side ∪ mkBranch yh_side →
        ((u_e = u₀ ∧ y_e = ye_side) ∨ u_e ∈ mkBranch ye_side) →
        ∃ M : Fin 5 → Finset (Fin 5), StrongPath M ∧
          ∀ a b : Fin 5, b ∈ M a →
            ∃ c : V → Fin 5,
              ¬ (cycleGraph 5).Adj a (c u₀) ∧ ¬ (cycleGraph 5).Adj (c u_e) b ∧
              (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∈ S →
                ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
              (∀ v ∈ S, ∀ y, G.Adj v y → otherEnd G v y ∉ S →
                (v, y) ≠ (u₀, y₀) → (v, y) ≠ (u_e, y_e) →
                ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
      intro ye_side yh_side hye_adj hyh_adj hne_eh hall_eh hdisj_eh hcov_eh hloc
      obtain ⟨ah, ch, hch_in, hch_out, hch_int, hch_ext, hch_u0⟩ := hhang yh_side hyh_adj
      rcases hloc with ⟨rfl, rfl⟩ | hue_in
      · -- Base case: u_e = u₀ and y_e = ye_side (which leaves S, so mkBranch ye_side = ∅!)
        have hBe_empty : mkBranch y_e = ∅ := by simp [mkBranch, hy_e_out]
        have hS_er : S.erase u_e = mkBranch yh_side := by rw [hcov_eh, hBe_empty, Finset.empty_union]
        refine ⟨fun a => (nonAdjSet a ∩ nonAdjSet ah).biUnion nonAdjSet,
          strongPath_prestep strongPath_nonAdj (by rw [card_nonAdjSet]), fun a b hb => ?_⟩
        obtain ⟨c₀, hc₀_in, hc₀b⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨hc₀a, hc₀h⟩ := Finset.mem_inter.mp hc₀_in
        rw [mem_nonAdjSet] at hc₀a hc₀h hc₀b
        let c : V → Fin 5 := fun v => if v = u_e then c₀ else ch v
        refine ⟨c, by simp [c, hc₀a], by simp [c, hc₀b], ?_, ?_⟩
        · intro v hv y hvy hend
          by_cases hvu : v = u_e
          · subst hvu
            have hne_end : otherEnd G v y ≠ v := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hvy
            rcases hall_eh y hvy with rfl | rfl | rfl
            · exact absurd hend hy₀_out
            · exact absurd hend hy_e_out
            · simp only [c, ↓reduceIte, hne_end, hch_in hend]; exact fun h => hc₀h h.symm
          · have hvh : v ∈ mkBranch yh_side := by rw [← hS_er]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
            by_cases heu : otherEnd G v y = u_e
            · have hvw := hch_u0 v hvh y hvy heu
              have hin : otherEnd G u_e yh_side ∈ S := hvw ▸ hv
              simp only [c, hvu, heu, ↓reduceIte]
              rw [hvw, hch_in hin]; exact hc₀h
            · have hmemh : otherEnd G v y ∈ mkBranch yh_side := hstay yh_side v hvh y hvy hend heu
              simp only [c, hvu, heu, ↓reduceIte]; exact hch_int v hvh y hvy hmemh
        · intro v hv y hvy hout hne0 hnee
          by_cases hvu : v = u_e
          · subst hvu
            simp only [c, ↓reduceIte]
            rcases hall_eh y hvy with rfl | rfl | rfl
            · exact absurd rfl hne0
            · exact absurd rfl hnee
            · rw [hch_out hout]; exact fun h => hc₀h h.symm
          · have hvh : v ∈ mkBranch yh_side := by rw [← hS_er]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
            have heu : otherEnd G v y ≠ u_e := fun h => hout (h.symm ▸ hu₀)
            have hnot_h : otherEnd G v y ∉ mkBranch yh_side := fun h => by
              dsimp only [mkBranch] at h; split_ifs at h
              · exact hout (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
              · simp at h
            simp only [c, hvu, ↓reduceIte]; exact hch_ext v hvh y hvy hnot_h heu
      · -- Inductive step: u_e ∈ mkBranch ye_side!
        have hin_e : otherEnd G u₀ ye_side ∈ S := by
          by_contra hnot; simp [mkBranch, hnot] at hue_in
        let Be := mkBranch ye_side
        have hBe_eq : Be = (S.erase u₀).filter (ReachInB G hM (S.erase u₀) (otherEnd G u₀ ye_side)) := by
          simp [Be, mkBranch, hin_e]
        have hBe_sub : Be ⊆ S := fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp (hBe_eq ▸ hx)).1).2
        have hu0_notBe : u₀ ∉ Be := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hBe_eq ▸ h)).1).1 rfl
        have hue_ne_u0 : u_e ≠ u₀ := fun h => hu0_notBe (h ▸ hue_in)
        have hBe_lt : Be.card < n := by
          rw [← hcard]
          calc Be.card ≤ (S.erase u₀).card := Finset.card_le_card (by rw [hBe_eq]; exact Finset.filter_subset _ _)
            _ = S.card - 1 := Finset.card_erase_of_mem hu₀
            _ < S.card := by have := Finset.card_pos.mpr ⟨u₀, hu₀⟩; omega
        let w := otherEnd G u₀ ye_side
        have hw_ne : w ≠ u₀ := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hye_adj
        have hw_Be : w ∈ Be := by
          rw [hBe_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne, hin_e⟩,
            reachInB_refl hM (Finset.mem_erase.mpr ⟨hw_ne, hin_e⟩)⟩
        have hBe_conn : ∀ v ∈ Be, ReachInB G hM Be w v := fun v hv => by
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (hBe_eq ▸ hv)).2
          refine ⟨p, fun z hz => by
            rw [hBe_eq]; exact Finset.mem_filter.mpr ⟨hp z hz,
              ⟨p.takeUntil z hz, fun t ht => hp t (walk_mem_support_takeUntil p hz ht)⟩⟩⟩
        let yp := otherPrev G u₀ ye_side
        have hyp_adj : G.Adj w yp := otherDart_adj G hye_adj
        have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hSVB hu₀))) hye_adj
        have hyp_end : otherEnd G w yp = u₀ := congrArg Prod.fst ho
        have hye_out_Be : otherEnd G u_e y_e ∉ Be := fun h => hy_e_out (hBe_sub h)
        have hne_ex_Be : (u_e, y_e) ≠ (w, yp) := fun heq => by
          have h1 : u_e = w := congrArg Prod.fst heq; have h2 : y_e = yp := congrArg Prod.snd heq
          subst h1; subst h2; exact hy_e_out (hyp_end.symm ▸ hu₀)
        obtain ⟨M₁, hM₁sp, hM₁ext⟩ := ih Be.card hBe_lt Be (fun v hv => hS111 v (hBe_sub hv))
          w hw_Be hBe_conn yp hyp_adj (hyp_end.symm ▸ hu0_notBe) hue_in hye_out_Be hne_ex_Be rfl
        have huniq_u0_e : ∀ v ∈ Be, ∀ z, G.Adj v z → otherEnd G v z = u₀ → v = w ∧ z = yp := by
          intro v hv z hvz hzu
          have hvw : v = w := by
            by_contra hvw
            have hadj_vu : (graphB G hM).Adj u₀ v :=
              ((graphB_adj_iff hM).mpr ⟨hSVB (hBe_sub hv), hSVB hu₀, z, hvz, hall1 v (hBe_sub hv) z hvz, hzu⟩).symm
            have hadj_wu : (graphB G hM).Adj u₀ w :=
              (graphB_adj_iff hM).mpr ⟨hSVB hu₀, hSVB hin_e, ye_side, hye_adj, hall1 u₀ hu₀ ye_side hye_adj, rfl⟩
            have hd := reachInB_branches_disjoint (S := S) hM hadj_wu hadj_vu (Ne.symm hvw)
            exact Finset.disjoint_left.mp hd (hBe_eq ▸ hv)
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hBe_eq ▸ hv)).1,
                reachInB_refl hM (Finset.mem_filter.mp (hBe_eq ▸ hv)).1⟩)
          refine ⟨hvw, ?_⟩
          by_contra hne_z
          exact no_parallel_1threads_VB hM (hSVB (hBe_sub hv)) (hSVB hu₀) hvz (hvw.symm ▸ hyp_adj) hne_z
            (hall1 v (hBe_sub hv) z hvz) (hall1 v (hBe_sub hv) yp (hvw.symm ▸ hyp_adj)) hzu (hvw.symm ▸ hyp_end)
        refine ⟨fun a => (nonAdjSet a ∩ nonAdjSet ah).biUnion M₁,
          strongPath_prestep hM₁sp (by rw [card_nonAdjSet]), fun a b hb => ?_⟩
        obtain ⟨c₀, hc₀_in, hbM₁⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨hc₀a, hc₀h⟩ := Finset.mem_inter.mp hc₀_in
        rw [mem_nonAdjSet] at hc₀a hc₀h
        obtain ⟨ce, hce_p, hce_e, hce_int, hce_ext⟩ := hM₁ext c₀ b hbM₁
        let c : V → Fin 5 := fun v => if v = u₀ then c₀ else if v ∈ Be then ce v else ch v
        have hue_Be : u_e ∈ Be := hue_in
        refine ⟨c, by simp [c, hc₀a], by simp [c, hue_ne_u0, hue_Be, hce_e], ?_, ?_⟩
        · intro v hv y hvy hend
          by_cases hvu : v = u₀
          · subst hvu
            have hne_end : otherEnd G v y ≠ v := hM.no_loop_thread (VB_subset_V3 G (hSVB hu₀)) hvy
            rcases hall_eh y hvy with hy0 | hye | hyh
            · rw [hy0] at hend; exact absurd hend hy₀_out
            · rw [hye]; simp only [c, ↓reduceIte, show otherEnd G v ye_side = w from rfl, hw_ne, hw_Be]
              exact hce_p
            · have hmemh : otherEnd G v y ∈ mkBranch yh_side := by
                rw [hyh]; simp only [mkBranch, hyh ▸ hend, ↓reduceIte, Finset.mem_filter]
                exact ⟨Finset.mem_erase.mpr ⟨hyh ▸ hne_end, hyh ▸ hend⟩,
                  reachInB_refl hM (Finset.mem_erase.mpr ⟨hyh ▸ hne_end, hyh ▸ hend⟩)⟩
              have hnot_e : otherEnd G v y ∉ Be := Finset.disjoint_right.mp hdisj_eh hmemh
              simp only [c, ↓reduceIte, hne_end, hnot_e]
              rw [hyh, hch_in (hyh ▸ hend)]
              exact fun h => hc₀h h.symm
          · have hv_er : v ∈ Be ∪ mkBranch yh_side := by rw [← hcov_eh]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
            rcases Finset.mem_union.mp hv_er with hve | hvh
            · by_cases heu : otherEnd G v y = u₀
              · obtain ⟨hvw, _⟩ := huniq_u0_e v hve y hvy heu
                simp only [c, hvu, hve, heu, ↓reduceIte]
                rw [hvw]; exact fun h => hce_p h.symm
              · have hmeme : otherEnd G v y ∈ Be := hstay ye_side v hve y hvy hend heu
                simp only [c, hvu, hve, heu, hmeme, ↓reduceIte]
                exact hce_int v hve y hvy hmeme
            · have hv_note : v ∉ Be := Finset.disjoint_right.mp hdisj_eh hvh
              by_cases heu : otherEnd G v y = u₀
              · have hvw := hch_u0 v hvh y hvy heu
                have hin : otherEnd G u₀ yh_side ∈ S := hvw ▸ hv
                simp only [c, hvu, hv_note, heu, ↓reduceIte]
                rw [hvw, hch_in hin]
                exact hc₀h
              · have hmemh : otherEnd G v y ∈ mkBranch yh_side := hstay yh_side v hvh y hvy hend heu
                have hnot_e : otherEnd G v y ∉ Be := Finset.disjoint_right.mp hdisj_eh hmemh
                simp only [c, hvu, hv_note, heu, hnot_e, ↓reduceIte]
                exact hch_int v hvh y hvy hmemh
        · intro v hv y hvy hout hne0 hnee
          by_cases hvu : v = u₀
          · subst hvu
            simp only [c, ↓reduceIte]
            rcases hall_eh y hvy with rfl | rfl | rfl
            · exact absurd rfl hne0
            · exact absurd hin_e hout
            · rw [hch_out hout]; exact fun h => hc₀h h.symm
          · have hv_er : v ∈ Be ∪ mkBranch yh_side := by rw [← hcov_eh]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
            have heu : otherEnd G v y ≠ u₀ := fun h => hout (h.symm ▸ hu₀)
            rcases Finset.mem_union.mp hv_er with hve | hvh
            · have hnot_e : otherEnd G v y ∉ Be := fun h => hout (hBe_sub h)
              have hne_p : (v, y) ≠ (w, yp) := fun heq => by
                have h1 : v = w := congrArg Prod.fst heq; have h2 : y = yp := congrArg Prod.snd heq
                subst h1; subst h2; exact heu hyp_end
              simp only [c, hvu, hve, ↓reduceIte]
              exact hce_ext v hve y hvy hnot_e hne_p hnee
            · have hv_note : v ∉ Be := Finset.disjoint_right.mp hdisj_eh hvh
              have hnot_h : otherEnd G v y ∉ mkBranch yh_side := fun h => by
                dsimp only [mkBranch] at h; split_ifs at h
                · exact hout (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
                · simp at h
              simp only [c, hvu, hv_note, ↓reduceIte]
              exact hch_ext v hvh y hvy hnot_h heu
    -- Dispatch to whichever side (y₁ or y₂) contains (u_e, y_e)!
    by_cases hue0 : u_e = u₀
    · subst hue0
      rcases hu0_all y_e hy_e_adj with hy0 | hy1 | hy2
      · rw [hy0] at hne_ex; exact absurd rfl hne_ex
      · exact hsplit_case y₁ y₂ hy1_adj hy2_adj hne12 hu0_all hbr_disj hcov (Or.inl ⟨rfl, hy1⟩)
      · exact hsplit_case y₂ y₁ hy2_adj hy1_adj hne12.symm
          (fun y hy => by rcases hu0_all y hy with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
          hbr_disj.symm (by rw [hcov, Finset.union_comm]) (Or.inl ⟨rfl, hy2⟩)
    · have hue_er : u_e ∈ mkBranch y₁ ∪ mkBranch y₂ := by rw [← hcov]; exact Finset.mem_erase.mpr ⟨hue0, hu_e⟩
      rcases Finset.mem_union.mp hue_er with h1 | h2
      · exact hsplit_case y₁ y₂ hy1_adj hy2_adj hne12 hu0_all hbr_disj hcov (Or.inr h1)
      · exact hsplit_case y₂ y₁ hy2_adj hy1_adj hne12.symm
          (fun y hy => by rcases hu0_all y hy with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
          hbr_disj.symm (by rw [hcov, Finset.union_comm]) (Or.inr h2)

/-! ### Part 5: Active Type-B Tree Decomposition (1, 2, and 3 Exits) -/

/-- Helper: in an active Type-B component `T = compB G hM r` with `is211 G r`, every vertex
`v ∈ T.erase r` is `(1, 1, 1)`. -/
lemma activeB_erase_root_111 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {r : V} (hr : is211 G r) {v : V} (hv : v ∈ (compB G hM r).erase r) : is111 G v := by
  obtain ⟨hne, hvT⟩ := Finset.mem_erase.mp hv
  obtain ⟨hvVB, hreach⟩ := (mem_compB hM).mp hvT
  rcases (mem_VB G).mp hvVB with hv211 | hv111
  · exact absurd (graphB_at_most_one_211 hM hr hv211 (Ne.symm hne) hreach) id
  · exact hv111

/-- Helper: every `1`-thread from `v ∈ T = compB G hM r` to `w ∈ VB G` lands in `T`. -/
lemma compB_closed_1thread {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {r v y : V} (hv : v ∈ compB G hM r) (hvy : G.Adj v y) (ht1 : tLen G v y = 1)
    (hwVB : otherEnd G v y ∈ VB G) : otherEnd G v y ∈ compB G hM r := by
  obtain ⟨hvVB, hrv⟩ := (mem_compB hM).mp hv
  exact (mem_compB hM).mpr ⟨hwVB, hrv.trans (SimpleGraph.Adj.reachable ((graphB_adj_iff hM).mpr ⟨hvVB, hwVB, y, hvy, ht1, rfl⟩))⟩

/-- Helper: `compB G hM r` is connected inside itself (`ReachInB`). -/
lemma compB_reachInB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {r u v : V} (hu : u ∈ compB G hM r) (hv : v ∈ compB G hM r) :
    ReachInB G hM (compB G hM r) u v := by
  obtain ⟨_, hru⟩ := (mem_compB hM).mp hu
  obtain ⟨_, hrv⟩ := (mem_compB hM).mp hv
  obtain ⟨p⟩ := hru.symm.trans hrv
  refine ⟨p, fun x hx => ?_⟩
  have hux : (graphB G hM).Reachable u x := ⟨p.takeUntil x hx⟩
  have hxVB : x ∈ VB G := by
    by_cases hxu : x = u
    · rw [hxu]; exact ((mem_compB hM).mp hu).1
    · cases hq : p.takeUntil x hx with
      | nil => exact absurd rfl hxu
      | @cons _ w _ huw _ =>
        have hlast := (p.takeUntil x hx).reverse
        cases hr' : hlast with
        | nil => exact absurd rfl hxu
        | @cons _ _ _ hxw _ => exact ((graphB_adj_iff hM).mp hxw).1
  exact (mem_compB hM).mpr ⟨hxVB, hru.trans hux⟩

/-- Helper: extract the two `1`-threads `y₁, y₂` and one `2`-thread `y₂t` of a `(2, 1, 1)`-vertex `r`. -/
lemma extract_211_darts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G) {r : V} (hr : is211 G r) :
    ∃ y₁ y₂ y2t : V,
      G.Adj r y₁ ∧ G.Adj r y₂ ∧ G.Adj r y2t ∧
      tLen G r y₁ = 1 ∧ tLen G r y₂ = 1 ∧ tLen G r y2t = 2 ∧
      y₁ ≠ y₂ ∧ y₁ ≠ y2t ∧ y₂ ≠ y2t ∧
      ∀ y, G.Adj r y → y = y₁ ∨ y = y₂ ∨ y = y2t := by
  obtain ⟨y2t, hy2t_eq⟩ := Finset.card_eq_one.mp hr.2.1
  have hy2t_m : y2t ∈ (G.neighborFinset r).filter (fun y => tLen G r y = 2) := by rw [hy2t_eq]; simp
  obtain ⟨hy2t_nb, hy2t_t⟩ := Finset.mem_filter.mp hy2t_m
  have hy2t_adj : G.Adj r y2t := (G.mem_neighborFinset r y2t).mp hy2t_nb
  obtain ⟨y₁, y₂, hne12, hy12_eq⟩ := Finset.card_eq_two.mp hr.2.2
  have hy1_m : y₁ ∈ (G.neighborFinset r).filter (fun y => tLen G r y = 1) := by rw [hy12_eq]; simp
  have hy2_m : y₂ ∈ (G.neighborFinset r).filter (fun y => tLen G r y = 1) := by rw [hy12_eq]; simp
  obtain ⟨hy1_nb, hy1_t⟩ := Finset.mem_filter.mp hy1_m
  obtain ⟨hy2_nb, hy2_t⟩ := Finset.mem_filter.mp hy2_m
  have hy1_adj : G.Adj r y₁ := (G.mem_neighborFinset r y₁).mp hy1_nb
  have hy2_adj : G.Adj r y₂ := (G.mem_neighborFinset r y₂).mp hy2_nb
  have h1ne : y₁ ≠ y2t := fun h => by rw [h, hy2t_t] at hy1_t; omega
  have h2ne : y₂ ≠ y2t := fun h => by rw [h, hy2t_t] at hy2_t; omega
  refine ⟨y₁, y₂, y2t, hy1_adj, hy2_adj, hy2t_adj, hy1_t, hy2_t, hy2t_t, hne12, h1ne, h2ne, fun y hy => ?_⟩
  have hge1 := tLen_ne_zero_of_mem_VB hM ((mem_VB G).mpr (Or.inl hr)) hy
  have hle2 := hM.tLen_le_two ((mem_V3 G).mpr (by have := hr.1; omega)) hy
  have : tLen G r y = 1 ∨ tLen G r y = 2 := by omega
  rcases this with h1 | h2
  · have hm : y ∈ (G.neighborFinset r).filter (fun z => tLen G r z = 1) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset r y).mpr hy, h1⟩
    rw [hy12_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · have hm : y ∈ (G.neighborFinset r).filter (fun z => tLen G r z = 2) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset r y).mpr hy, h2⟩
    rw [hy2t_eq, Finset.mem_singleton] at hm
    exact Or.inr (Or.inr hm)

/-- **Active Type-B Tree Dart Counts (for Discharging):**
For an active component `T = compB G hM r` (`is211 G r`):
- internal `1`-thread darts sum to `2 * (T.card - 1)`,
- exiting `1`-thread darts (`tLen = 1 ∧ otherEnd ∉ T`) sum to `T.card + 1`,
- `2`-thread darts sum to `1`. -/
lemma activeB_dart_counts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {r : V} (hr : is211 G r) :
    let T := compB G hM r
    (∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card = 2 * (T.card - 1)) ∧
    (∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∉ T)).card = T.card + 1) ∧
    (∑ u ∈ T, cntLen G u 2 = 1) := by
  intro T
  have hrT : r ∈ T := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr))
  have hTne : T.Nonempty := ⟨r, hrT⟩
  have h1 : ∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card =
      2 * (T.card - 1) :=
    tree_internal_darts_eq hM T (compB_subset_VB G hM r) hTne (fun u hu v hv => compB_reachInB hM hu hv)
  have htotal1 : ∑ u ∈ T, cntLen G u 1 = 3 * T.card - 1 := by
    rw [← Finset.add_sum_erase _ _ hrT]
    have hrest : ∀ u ∈ T.erase r, cntLen G u 1 = 3 := fun u hu => (activeB_erase_root_111 hM hr hu).2
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hrT, hr.2.2]
    have := Finset.card_pos.mpr hTne; omega
  have hsplit : ∀ u ∈ T,
      ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card +
      ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∉ T)).card =
      cntLen G u 1 := fun u _ => by
    unfold cntLen
    have heq : (G.neighborFinset u).filter (fun y => tLen G u y = 1) =
        (G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T) ∪
        (G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∉ T) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint
        ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T))
        ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∉ T)) :=
      Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [heq, Finset.card_union_of_disjoint hd]
  have h2 : ∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∉ T)).card =
      T.card + 1 := by
    have hadd : (∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∈ T)).card) +
        (∑ u ∈ T, ((G.neighborFinset u).filter (fun y => tLen G u y = 1 ∧ otherEnd G u y ∉ T)).card) =
        ∑ u ∈ T, cntLen G u 1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsplit
    have := Finset.card_pos.mpr hTne; omega
  have h3 : ∑ u ∈ T, cntLen G u 2 = 1 := by
    rw [← Finset.add_sum_erase _ _ hrT]
    have hrest : ∀ u ∈ T.erase r, cntLen G u 2 = 0 := fun u hu => by
      have h111 := activeB_erase_root_111 hM hr hu
      have hsum := cntLen_sum_eq_deg hM (VB_subset_V3 G (compB_subset_VB G hM r (Finset.mem_of_mem_erase hu)))
      have := h111.1; have := h111.2; omega
    rw [Finset.sum_congr rfl hrest, Finset.sum_const_zero, add_zero, hr.2.1]
  exact ⟨h1, h2, h3⟩

/-- **1-Exit Active Type-B Tree Theorem (`activeTree_one_exit`):**
Given an active Type-B tree `T = compB G hM r` (`is211 G r`), a single leaving `1`-thread dart
`(u_e, y_e)` (`u_e ∈ T`, `tLen = 1`, `otherEnd G u_e y_e ∉ T`), and external colours `extCol`
for all OTHER leaving `1`-thread darts of `T`, there exist `x_r : Fin 5` and a **`StrongPath`
transfer matrix `M`** such that for any `cr ∈ nonAdjSet x_r` and any `cw ∈ M cr`, there exists
a colouring `c : V → Fin 5` of `T` with `c r = cr`, compatible with `cw` on `(u_e, y_e)`, with
all internal `1`-threads of `T`, and with `extCol` on all other leaving `1`-threads of `T`! -/
theorem activeTree_one_exit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : MinC5 G)
    {r : V} (hr : is211 G r)
    (u_e y_e : V) (hu_e : u_e ∈ compB G hM r) (hy_e_adj : G.Adj u_e y_e)
    (hy_e_t1 : tLen G u_e y_e = 1) (hy_e_out : otherEnd G u_e y_e ∉ compB G hM r)
    (extCol : V → V → Fin 5) :
    ∃ (x_r : Fin 5) (M : Fin 5 → Finset (Fin 5)), StrongPath M ∧
      ∀ cr ∈ nonAdjSet x_r, ∀ cw ∈ M cr,
        ∃ c : V → Fin 5,
          c r = cr ∧
          ¬ (cycleGraph 5).Adj (c u_e) cw ∧
          (∀ v ∈ compB G hM r, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∈ compB G hM r →
            ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
          (∀ v ∈ compB G hM r, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∉ compB G hM r →
            (v, y) ≠ (u_e, y_e) → ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
  let T := compB G hM r
  have hrT : r ∈ T := self_mem_compB hM ((mem_VB G).mpr (Or.inl hr))
  have hTVB : T ⊆ VB G := compB_subset_VB G hM r
  obtain ⟨y₁, y₂, y2t, hy1_adj, hy2_adj, hy2t_adj, hy1_t, hy2_t, hy2t_t, hne12, h1ne, h2ne, hr_all⟩ :=
    extract_211_darts hM hr
  -- Note: any 1-thread leaving r is either y₁ or y₂!
  let mkBr : V → Finset V := fun y =>
    if otherEnd G r y ∈ T then
      (T.erase r).filter (ReachInB G hM (T.erase r) (otherEnd G r y))
    else ∅
  have hdisj12 : Disjoint (mkBr y₁) (mkBr y₂) := by
    dsimp only [mkBr]
    split_ifs with h1 h2
    · have hwne : otherEnd G r y₁ ≠ otherEnd G r y₂ := fun heq =>
        no_parallel_1threads_VB hM (hTVB hrT) (hTVB h1) hy1_adj hy2_adj hne12 hy1_t hy2_t rfl heq.symm
      exact reachInB_branches_disjoint hM
        ((graphB_adj_iff hM).mpr ⟨hTVB hrT, hTVB h1, y₁, hy1_adj, hy1_t, rfl⟩)
        ((graphB_adj_iff hM).mpr ⟨hTVB hrT, hTVB h2, y₂, hy2_adj, hy2_t, rfl⟩) hwne
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  have hcov : T.erase r = mkBr y₁ ∪ mkBr y₂ := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxne, hxT⟩ := Finset.mem_erase.mp hx
      obtain ⟨p, hp⟩ := compB_reachInB hM hrT hxT
      let q := p.toPath
      have hq_sup : ∀ z ∈ q.1.support, z ∈ T := fun z hz => hp z (walk_mem_support_toPath p hz)
      cases hq : q.1 with
      | nil => exact absurd rfl hxne.symm
      | @cons _ w _ hrw s =>
        have hr_not : r ∉ s.support := by
          have hnd := q.2.support_nodup; rw [hq, Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
        obtain ⟨_, _, y, hry, hyt1, hyw⟩ := (graphB_adj_iff hM).mp hrw
        have hwT : w ∈ T := hq_sup w (by rw [hq]; simp)
        have hreach : ReachInB G hM (T.erase r) (otherEnd G r y) x :=
          ⟨s.copy hyw.symm rfl, fun z hz => by
            rw [Walk.support_copy] at hz
            exact Finset.mem_erase.mpr ⟨fun heq => hr_not (heq ▸ hz), hq_sup z (by rw [hq]; simp [hz])⟩⟩
        rcases hr_all y hry with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by simp [mkBr, hyw ▸ hwT, hx, hreach])
        · exact Finset.mem_union_right _ (by simp [mkBr, hyw ▸ hwT, hx, hreach])
        · rw [hy2t_t] at hyt1; omega
    · intro hx
      rcases Finset.mem_union.mp hx with h | h <;>
        (dsimp only [mkBr] at h; split_ifs at h; exact (Finset.mem_filter.mp h).1; simp at h)
  have hstay : ∀ (y v : V), v ∈ mkBr y → ∀ z, G.Adj v z → tLen G v z = 1 → otherEnd G v z ∈ T →
      otherEnd G v z ≠ r → otherEnd G v z ∈ mkBr y := by
    intro y v hv z hvz hzt1 hzT hner
    dsimp only [mkBr] at hv ⊢
    split_ifs at hv ⊢ with hin
    · obtain ⟨hv_er, hv_r⟩ := Finset.mem_filter.mp hv
      have hz_er : otherEnd G v z ∈ T.erase r := Finset.mem_erase.mpr ⟨hner, hzT⟩
      have hadj : (graphB G hM).Adj v (otherEnd G v z) :=
        (graphB_adj_iff hM).mpr ⟨hTVB (Finset.mem_erase.mp hv_er).2, hTVB hzT, z, hvz, hzt1, rfl⟩
      exact Finset.mem_filter.mpr ⟨hz_er, reachInB_trans hM hv_r ⟨Walk.cons hadj Walk.nil, fun t ht => by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at ht
        rcases ht with h | h | h
        · rw [h]; exact hv_er
        · rw [h]; exact hz_er
        · simp at h⟩⟩
    · simp at hv
  -- Helper: solve a hanging branch off r!
  have hhang : ∀ (y : V), G.Adj r y → tLen G r y = 1 →
      ∃ (a : Fin 5) (cb : V → Fin 5),
        (otherEnd G r y ∈ T → cb (otherEnd G r y) = a) ∧
        (otherEnd G r y ∉ T → extCol r y = a) ∧
        (∀ v ∈ mkBr y, ∀ z, G.Adj v z → otherEnd G v z ∈ mkBr y →
          ¬ (cycleGraph 5).Adj (cb v) (cb (otherEnd G v z))) ∧
        (∀ v ∈ mkBr y, ∀ z, G.Adj v z → otherEnd G v z ∉ mkBr y → otherEnd G v z ≠ r →
          ¬ (cycleGraph 5).Adj (cb v) (extCol v z)) ∧
        (∀ v ∈ mkBr y, ∀ z, G.Adj v z → tLen G v z = 1 → otherEnd G v z = r → v = otherEnd G r y) := by
    intro y hry hyt1
    by_cases hin : otherEnd G r y ∈ T
    · let By := mkBr y
      have hBy_eq : By = (T.erase r).filter (ReachInB G hM (T.erase r) (otherEnd G r y)) := by simp [By, mkBr, hin]
      have hBy_sub_er : By ⊆ T.erase r := fun x hx => (Finset.mem_filter.mp (hBy_eq ▸ hx)).1
      have hBy_sub : By ⊆ T := fun x hx => (Finset.mem_erase.mp (hBy_sub_er hx)).2
      have hr_notBy : r ∉ By := fun h => (Finset.mem_erase.mp (hBy_sub_er h)).1 rfl
      let w := otherEnd G r y
      have hw_ne : w ≠ r := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hry
      have hw_By : w ∈ By := by
        rw [hBy_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne, hin⟩,
          reachInB_refl hM (Finset.mem_erase.mpr ⟨hw_ne, hin⟩)⟩
      have hBy_conn : ∀ v ∈ By, ReachInB G hM By w v := fun v hv => by
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (hBy_eq ▸ hv)).2
        refine ⟨p, fun z hz => by
          rw [hBy_eq]; exact Finset.mem_filter.mpr ⟨hp z hz,
            ⟨p.takeUntil z hz, fun t ht => hp t (walk_mem_support_takeUntil p hz ht)⟩⟩⟩
      let yp := otherPrev G r y
      have hyp_adj : G.Adj w yp := otherDart_adj G hry
      have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hTVB hrT))) hry
      have hyp_end : otherEnd G w yp = r := congrArg Prod.fst ho
      obtain ⟨cb, hcb_int, hcb_ext⟩ := exists_coloring_111_subtree hM By
        (fun v hv => activeB_erase_root_111 hM hr (hBy_sub_er hv)) w hw_By hBy_conn yp hyp_adj
        (hyp_end.symm ▸ hr_notBy) extCol
      have huniq_r : ∀ v ∈ By, ∀ z, G.Adj v z → tLen G v z = 1 → otherEnd G v z = r → v = w := by
        intro v hv z hvz hzt1 hzr
        by_contra hvw
        have hadj_vr : (graphB G hM).Adj r v :=
          ((graphB_adj_iff hM).mpr ⟨hTVB (hBy_sub hv), hTVB hrT, z, hvz, hzt1, hzr⟩).symm
        have hadj_wr : (graphB G hM).Adj r w :=
          (graphB_adj_iff hM).mpr ⟨hTVB hrT, hTVB hin, y, hry, hyt1, rfl⟩
        have hd := reachInB_branches_disjoint (S := T) hM hadj_wr hadj_vr (Ne.symm hvw)
        exact Finset.disjoint_left.mp hd (hBy_eq ▸ hv)
          (Finset.mem_filter.mpr ⟨hBy_sub_er hv, reachInB_refl hM (hBy_sub_er hv)⟩)
      refine ⟨cb w, cb, fun _ => rfl, fun h => absurd hin h, hcb_int, ?_, huniq_r⟩
      intro v hv z hvz hnotB hner
      refine hcb_ext v hv z hvz hnotB fun heq => ?_
      have h1 : v = w := congrArg Prod.fst heq; have h2 : z = yp := congrArg Prod.snd heq
      subst h1; subst h2; exact hner hyp_end
    · refine ⟨extCol r y, fun _ => 0, fun h => absurd h hin, fun _ => rfl, ?_, ?_, ?_⟩ <;>
        (intro v hv; simp [mkBr, hin] at hv)
  -- Helper: given exit side `ye` and hanging side `yh` (with `{ye, yh} = {y₁, y₂}`)!
  have hside : ∀ (ye yh : V),
      G.Adj r ye → G.Adj r yh → tLen G r ye = 1 → tLen G r yh = 1 → ye ≠ yh →
      (∀ y, G.Adj r y → tLen G r y = 1 → y = ye ∨ y = yh) →
      Disjoint (mkBr ye) (mkBr yh) → T.erase r = mkBr ye ∪ mkBr yh →
      ((u_e = r ∧ y_e = ye) ∨ u_e ∈ mkBr ye) →
      ∃ (x_r : Fin 5) (M : Fin 5 → Finset (Fin 5)), StrongPath M ∧
        ∀ cr ∈ nonAdjSet x_r, ∀ cw ∈ M cr,
          ∃ c : V → Fin 5,
            c r = cr ∧ ¬ (cycleGraph 5).Adj (c u_e) cw ∧
            (∀ v ∈ T, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∈ T →
              ¬ (cycleGraph 5).Adj (c v) (c (otherEnd G v y))) ∧
            (∀ v ∈ T, ∀ y, G.Adj v y → tLen G v y = 1 → otherEnd G v y ∉ T →
              (v, y) ≠ (u_e, y_e) → ¬ (cycleGraph 5).Adj (c v) (extCol v y)) := by
    intro ye yh hye_adj hyh_adj hye_t hyh_t hne_eh hall1_eh hdisj_eh hcov_eh hloc
    obtain ⟨ah, ch, hch_in, hch_out, hch_int, hch_ext, hch_r⟩ := hhang yh hyh_adj hyh_t
    rcases hloc with ⟨rfl, rfl⟩ | hue_in
    · -- Exit dart IS (r, y_e) directly! M = nonAdjSet!
      have hBe_emp : mkBr y_e = ∅ := by simp only [mkBr, T, hy_e_out, ↓reduceIte]
      have hTer : T.erase u_e = mkBr yh := by rw [hcov_eh, hBe_emp, Finset.empty_union]
      refine ⟨ah, nonAdjSet, strongPath_nonAdj, fun cr hcr cw hcw => ?_⟩
      rw [mem_nonAdjSet] at hcr hcw
      let c : V → Fin 5 := fun v => if v = u_e then cr else ch v
      refine ⟨c, by simp [c], by simp [c, hcw], ?_, ?_⟩
      · intro v hv y hvy hyt1 hend
        by_cases hvr : v = u_e
        · subst hvr
          have hne_end : otherEnd G v y ≠ v := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hvy
          rcases hall1_eh y hvy hyt1 with hye | hyh
          · rw [hye] at hend; exact absurd hend hy_e_out
          · simp only [c, ↓reduceIte, hne_end]
            rw [hyh, hch_in (hyh ▸ hend)]; exact fun h => hcr h.symm
        · have hvh : v ∈ mkBr yh := by rw [← hTer]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
          by_cases her : otherEnd G v y = u_e
          · have hvw := hch_r v hvh y hvy hyt1 her
            have hin : otherEnd G u_e yh ∈ T := hvw ▸ hv
            simp only [c, hvr, her, ↓reduceIte]
            rw [hvw, hch_in hin]; exact hcr
          · have hmemh : otherEnd G v y ∈ mkBr yh := hstay yh v hvh y hvy hyt1 hend her
            simp only [c, hvr, her, ↓reduceIte]; exact hch_int v hvh y hvy hmemh
      · intro v hv y hvy hyt1 hout hne
        by_cases hvr : v = u_e
        · subst hvr
          simp only [c, ↓reduceIte]
          rcases hall1_eh y hvy hyt1 with rfl | rfl
          · exact absurd rfl hne
          · rw [hch_out hout]; exact fun h => hcr h.symm
        · have hvh : v ∈ mkBr yh := by rw [← hTer]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
          have her : otherEnd G v y ≠ u_e := fun h => hout (h.symm ▸ hrT)
          have hnot_h : otherEnd G v y ∉ mkBr yh := fun h => by
            dsimp only [mkBr] at h; split_ifs at h
            · exact hout (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
            · simp at h
          simp only [c, hvr, ↓reduceIte]; exact hch_ext v hvh y hvy hnot_h her
    · -- Exit dart is inside mkBr ye! Apply exists_strongPath_branch to mkBr ye!
      have hin_e : otherEnd G r ye ∈ T := by
        by_contra hnot; simp [mkBr, hnot] at hue_in
      let Be := mkBr ye
      have hBe_eq : Be = (T.erase r).filter (ReachInB G hM (T.erase r) (otherEnd G r ye)) := by simp [Be, mkBr, hin_e]
      have hBe_sub_er : Be ⊆ T.erase r := fun x hx => (Finset.mem_filter.mp (hBe_eq ▸ hx)).1
      have hBe_sub : Be ⊆ T := fun x hx => (Finset.mem_erase.mp (hBe_sub_er hx)).2
      have hr_notBe : r ∉ Be := fun h => (Finset.mem_erase.mp (hBe_sub_er h)).1 rfl
      have hue_ner : u_e ≠ r := fun h => hr_notBe (h ▸ hue_in)
      let w := otherEnd G r ye
      have hw_ne : w ≠ r := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hye_adj
      have hw_Be : w ∈ Be := by
        rw [hBe_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne, hin_e⟩,
          reachInB_refl hM (Finset.mem_erase.mpr ⟨hw_ne, hin_e⟩)⟩
      have hBe_conn : ∀ v ∈ Be, ReachInB G hM Be w v := fun v hv => by
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (hBe_eq ▸ hv)).2
        refine ⟨p, fun z hz => by
          rw [hBe_eq]; exact Finset.mem_filter.mpr ⟨hp z hz,
            ⟨p.takeUntil z hz, fun t ht => hp t (walk_mem_support_takeUntil p hz ht)⟩⟩⟩
      let yp := otherPrev G r ye
      have hyp_adj : G.Adj w yp := otherDart_adj G hye_adj
      have ho := otherDart_otherDart G hM.minDeg_ge_two ((mem_V3 G).mp (VB_subset_V3 G (hTVB hrT))) hye_adj
      have hyp_end : otherEnd G w yp = r := congrArg Prod.fst ho
      have hye_out_Be : otherEnd G u_e y_e ∉ Be := fun h => hy_e_out (hBe_sub h)
      have hne_ex_Be : (u_e, y_e) ≠ (w, yp) := fun heq => by
        have h1 : u_e = w := congrArg Prod.fst heq; have h2 : y_e = yp := congrArg Prod.snd heq
        subst h1; subst h2; exact hy_e_out (hyp_end.symm ▸ hrT)
      obtain ⟨M, hMsp, hMext⟩ := exists_strongPath_branch hM Be
        (fun v hv => activeB_erase_root_111 hM hr (hBe_sub_er hv)) w hw_Be hBe_conn yp hyp_adj
        (hyp_end.symm ▸ hr_notBe) u_e y_e hue_in hy_e_adj hye_out_Be hne_ex_Be extCol
      have huniq_r_e : ∀ v ∈ Be, ∀ z, G.Adj v z → tLen G v z = 1 → otherEnd G v z = r → v = w := by
        intro v hv z hvz hzt1 hzr
        by_contra hvw
        have hadj_vr : (graphB G hM).Adj r v :=
          ((graphB_adj_iff hM).mpr ⟨hTVB (hBe_sub hv), hTVB hrT, z, hvz, hzt1, hzr⟩).symm
        have hadj_wr : (graphB G hM).Adj r w :=
          (graphB_adj_iff hM).mpr ⟨hTVB hrT, hTVB hin_e, ye, hye_adj, hye_t, rfl⟩
        have hd := reachInB_branches_disjoint (S := T) hM hadj_wr hadj_vr (Ne.symm hvw)
        exact Finset.disjoint_left.mp hd (hBe_eq ▸ hv)
          (Finset.mem_filter.mpr ⟨hBe_sub_er hv, reachInB_refl hM (hBe_sub_er hv)⟩)
      refine ⟨ah, M, hMsp, fun cr hcr cw hcw => ?_⟩
      rw [mem_nonAdjSet] at hcr
      obtain ⟨ce, hce_p, hce_e, hce_int, hce_ext⟩ := hMext cr cw hcw
      let c : V → Fin 5 := fun v => if v = r then cr else if v ∈ Be then ce v else ch v
      have hue_Be : u_e ∈ Be := hue_in
      refine ⟨c, by simp [c], by simp [c, hue_ner, hue_Be, hce_e], ?_, ?_⟩
      · intro v hv y hvy hyt1 hend
        by_cases hvr : v = r
        · subst hvr
          have hne_end : otherEnd G v y ≠ v := hM.no_loop_thread (VB_subset_V3 G (hTVB hrT)) hvy
          rcases hall1_eh y hvy hyt1 with hye | hyh
          · rw [hye]; simp only [c, ↓reduceIte, show otherEnd G v ye = w from rfl, hw_ne, hw_Be]; exact hce_p
          · have hmemh : otherEnd G v y ∈ mkBr yh := by
              rw [hyh]; simp only [mkBr, hyh ▸ hend, ↓reduceIte]
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyh ▸ hne_end, hyh ▸ hend⟩,
                reachInB_refl hM (Finset.mem_erase.mpr ⟨hyh ▸ hne_end, hyh ▸ hend⟩)⟩
            have hnot_e : otherEnd G v y ∉ Be := Finset.disjoint_right.mp hdisj_eh hmemh
            simp only [c, ↓reduceIte, hne_end, hnot_e]
            rw [hyh, hch_in (hyh ▸ hend)]; exact fun h => hcr h.symm
        · have hv_er : v ∈ Be ∪ mkBr yh := by rw [← hcov_eh]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
          rcases Finset.mem_union.mp hv_er with hve | hvh
          · by_cases her : otherEnd G v y = r
            · have hvw := huniq_r_e v hve y hvy hyt1 her
              simp only [c, hvr, hve, her, ↓reduceIte]
              rw [hvw]; exact fun h => hce_p h.symm
            · have hmeme : otherEnd G v y ∈ Be := hstay ye v hve y hvy hyt1 hend her
              simp only [c, hvr, hve, her, hmeme, ↓reduceIte]; exact hce_int v hve y hvy hmeme
          · have hv_note : v ∉ Be := Finset.disjoint_right.mp hdisj_eh hvh
            by_cases her : otherEnd G v y = r
            · have hvw := hch_r v hvh y hvy hyt1 her
              have hin : otherEnd G r yh ∈ T := hvw ▸ hv
              simp only [c, hvr, hv_note, her, ↓reduceIte]
              rw [hvw, hch_in hin]; exact hcr
            · have hmemh : otherEnd G v y ∈ mkBr yh := hstay yh v hvh y hvy hyt1 hend her
              have hnot_e : otherEnd G v y ∉ Be := Finset.disjoint_right.mp hdisj_eh hmemh
              simp only [c, hvr, hv_note, her, hnot_e, ↓reduceIte]; exact hch_int v hvh y hvy hmemh
      · intro v hv y hvy hyt1 hout hne
        by_cases hvr : v = r
        · subst hvr
          simp only [c, ↓reduceIte]
          rcases hall1_eh y hvy hyt1 with rfl | rfl
          · exact absurd hin_e hout
          · rw [hch_out hout]; exact fun h => hcr h.symm
        · have hv_er : v ∈ Be ∪ mkBr yh := by rw [← hcov_eh]; exact Finset.mem_erase.mpr ⟨hvr, hv⟩
          have her : otherEnd G v y ≠ r := fun h => hout (h.symm ▸ hrT)
          rcases Finset.mem_union.mp hv_er with hve | hvh
          · have hnot_e : otherEnd G v y ∉ Be := fun h => hout (hBe_sub h)
            have hne_p : (v, y) ≠ (w, yp) := fun heq => by
              have h1 : v = w := congrArg Prod.fst heq; have h2 : y = yp := congrArg Prod.snd heq
              subst h1; subst h2; exact her hyp_end
            simp only [c, hvr, hve, ↓reduceIte]
            exact hce_ext v hve y hvy hnot_e hne_p hne
          · have hv_note : v ∉ Be := Finset.disjoint_right.mp hdisj_eh hvh
            have hnot_h : otherEnd G v y ∉ mkBr yh := fun h => by
              dsimp only [mkBr] at h; split_ifs at h
              · exact hout (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
              · simp at h
            simp only [c, hvr, hv_note, ↓reduceIte]
            exact hch_ext v hvh y hvy hnot_h her
  -- Dispatch!
  have hall1_r : ∀ y, G.Adj r y → tLen G r y = 1 → y = y₁ ∨ y = y₂ := fun y hry hyt1 => by
    rcases hr_all y hry with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [hy2t_t] at hyt1; omega
  by_cases huer : u_e = r
  · subst huer
    rcases hall1_r y_e hy_e_adj hy_e_t1 with hy1 | hy2
    · exact hside y₁ y₂ hy1_adj hy2_adj hy1_t hy2_t hne12 hall1_r hdisj12 hcov (Or.inl ⟨rfl, hy1⟩)
    · exact hside y₂ y₁ hy2_adj hy1_adj hy2_t hy1_t hne12.symm
        (fun y hy ht => (hall1_r y hy ht).symm) hdisj12.symm (by rw [hcov, Finset.union_comm]) (Or.inl ⟨rfl, hy2⟩)
  · have hue_er : u_e ∈ mkBr y₁ ∪ mkBr y₂ := by rw [← hcov]; exact Finset.mem_erase.mpr ⟨huer, hu_e⟩
    rcases Finset.mem_union.mp hue_er with h1 | h2
    · exact hside y₁ y₂ hy1_adj hy2_adj hy1_t hy2_t hne12 hall1_r hdisj12 hcov (Or.inr h1)
    · exact hside y₂ y₁ hy2_adj hy1_adj hy2_t hy1_t hne12.symm
        (fun y hy ht => (hall1_r y hy ht).symm) hdisj12.symm (by rw [hcov, Finset.union_comm]) (Or.inr h2)

end PentagonThreeCycle
