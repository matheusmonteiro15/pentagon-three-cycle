module

public import PentagonThreeCycle.Threads

/-!
# Sparse Odd-Cycle Homomorphism Theorem

We prove the general sparse odd-cycle homomorphism theorem for all $k \ge 1$:

> **Theorem (`hom_odd_cycle_of_mad_lt_proof`):** For every $k \ge 1$, every finite simple graph $G$
> with odd girth at least $2k + 1$ and maximum average degree
> $\mathrm{mad}(G) < \frac{4k - 1}{2k - 1} = 2 + \frac{1}{2k - 1}$
> admits a graph homomorphism `G →g cycleGraph (2 * k + 1)`.

For $k = 1$ this says every finite graph with $\mathrm{mad}(G) < 3$ is $3$-colourable;
for $k = 2$ it yields $\mathrm{mad}(G) < \frac{7}{3} \implies G \to C_5$ for triangle-free graphs
(which is further sharpened to the exact threshold $\frac{12}{5}$ in `PentagonThreeCycle.HomC5`).

## Proof overview

By strong induction on $|V(G)|$, a minimal counterexample $G$ is connected, has minimum degree
$\delta(G) \ge 2$, and is not $2$-regular (as connected $2$-regular graphs are cycles of even length
or length $\ge 2k + 1$, which map to $C_{2k+1}$). Thus $V_{\ge 3} \ne \emptyset$. In the maximal
thread decomposition (`Threads.lean`):
1. Every thread has distinct endpoints (`otherEnd G u y ≠ u`) and length `tLen G u y ≤ 2 * k - 2`
   (by `extend_single_thread`).
2. Every vertex $u \in V_{\ge 3}$ satisfies
   $\sum_{y \in N(u)} \mathrm{tLen}(u, y) \le (2k - 1)\deg(u) - (2k + 1)$;
   otherwise deleting $u$ and its incident threads leaves a proper induced subgraph whose
   $C_{2k+1}$-homomorphism forbids at most $\sum_y (2k - 1 - s_y) < 2k + 1$ colours for $u$.
3. Combining this with `two_mul_card_V2_eq_sum_tLen` and handshaking gives
   $2((2k - 1) \cdot 2|E(G)| - (4k - 1)|V(G)|) \ge (2k - 1)\sum_{u \in V_{\ge 3}}(\deg(u) - 3) \ge 0$,
   contradicting $\mathrm{mad}(G) < \frac{4k - 1}{2k - 1}$.
-/

@[expose] public section

open SimpleGraph

namespace PentagonThreeCycle

/-! ### Induced-subgraph edge count and minimal-counterexample helpers -/

/-- Twice the number of edges of `G.induce (Finset.univ : Set V)` equals `∑ v, G.degree v`. -/
lemma two_mul_card_edgeFinset_induce_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = ∑ v : V, G.degree v := by
  classical
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  let e : {v : V // v ∈ (Finset.univ : Finset V)} ≃ V :=
    ⟨Subtype.val, fun v => ⟨v, Finset.mem_univ v⟩, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_)
    (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ?_)
  · exact (G.mem_neighborFinset _ _).mpr (((G.induce _).mem_neighborFinset x a).mp ha)
  · exact ⟨⟨b, Finset.mem_univ b⟩,
      ((G.induce _).mem_neighborFinset x ⟨b, Finset.mem_univ b⟩).mpr ((G.mem_neighborFinset _ _).mp hb),
      rfl⟩

/-- Pulling back an induced subgraph `H = G.induce T` along a subset `S ⊆ T` preserves edge count. -/
lemma card_edgeFinset_induce_subtype {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (S : Finset {v : V // v ∈ (T : Set V)}) :
    ((G.induce (T : Set V)).induce (S : Set {v : V // v ∈ (T : Set V)})).edgeFinset.card =
      (G.induce ((S.image Subtype.val : Finset V) : Set V)).edgeFinset.card := by
  classical
  let e : {x : {v : V // v ∈ (T : Set V)} // x ∈ (S : Set {v : V // v ∈ (T : Set V)})} ≃
      {v : V // v ∈ ((S.image Subtype.val : Finset V) : Set V)} :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      invFun := fun ⟨v, hv⟩ =>
        let h := Finset.mem_image.mp hv
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        exact (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, hx, rfl⟩)).choose_spec.2
      right_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        exact (Finset.mem_image.mp hv).choose_spec.2 }
  have hiso : (G.induce (T : Set V)).induce (S : Set {v : V // v ∈ (T : Set V)}) ≃g
      G.induce ((S.image Subtype.val : Finset V) : Set V) :=
    ⟨e, fun {a b} => Iff.rfl⟩
  rw [← Nat.mul_left_cancel_iff (by omega : 0 < 2),
    ← SimpleGraph.sum_degrees_eq_twice_card_edges,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact Fintype.sum_equiv hiso.toEquiv _ _ fun x => (hiso.degree_eq x).symm

/-- Any odd cycle in an induced subgraph lifts to an odd cycle of the same length in `G`. -/
lemma oddGirth_induce {V : Type*} (G : SimpleGraph V) (S : Set V) {g : ℕ}
    (hodd : ∀ {v : V} (c : G.Walk v v), c.IsCycle → Odd c.length → g ≤ c.length) :
    ∀ {v : S} (c : (G.induce S).Walk v v), c.IsCycle → Odd c.length → g ≤ c.length := by
  intro v c hc hlen
  let c' := c.map (Embedding.induce (G := G) S).toHom
  have hc' : c'.IsCycle := hc.map (Embedding.induce (G := G) S).injective
  have hlen' : Odd c'.length := by simp only [c', Walk.length_map]; exact hlen
  have hle := hodd c' hc' hlen'
  rw [Walk.length_map] at hle
  exact hle

/-- Deleting only the internal degree-`2` vertices of a single thread `(u, y)` (with `tLen ≥ 1`)
extends any `C_{2k+1}`-homomorphism of the remaining graph whenever the two endpoints are joined
by a walk of length `tLen G u y + 1` in `C_{2k+1}`. -/
theorem extend_single_thread {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {k : ℕ} {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) (hlen : 1 ≤ tLen G u y)
    (f : G.induce ((Finset.univ \ (threadInternals G u y).toFinset : Finset V) : Set V) →g
      cycleGraph (2 * k + 1))
    (hu_out : u ∈ Finset.univ \ (threadInternals G u y).toFinset)
    (hv_out : otherEnd G u y ∈ Finset.univ \ (threadInternals G u y).toFinset)
    (hwalk : WalkOfLen k (tLen G u y + 1) (f ⟨u, hu_out⟩) (f ⟨otherEnd G u y, hv_out⟩)) :
    Nonempty (G →g cycleGraph (2 * k + 1)) := by
  classical
  let I : Finset V := (threadInternals G u y).toFinset
  obtain ⟨p, hp⟩ := hwalk
  have hnodup := threadInternals_nodup G hδ hu huy
  have hspec := tLen_spec G hδ hu huy
  let g : V → Fin (2 * k + 1) := fun v =>
    if hv : v ∈ I then
      let j := (List.mem_map.mp (List.mem_toFinset.mp hv)).choose
      p.getVert (j + 1)
    else f ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hg_out : ∀ (v : V) (hv : v ∈ Finset.univ \ I), g v = f ⟨v, hv⟩ := by
    intro v hv
    have hnot : v ∉ I := (Finset.mem_sdiff.mp hv).2
    simp [g, hnot]
  have hg_vert : ∀ i ≤ tLen G u y, g (threadPair G u y i).1 = p.getVert i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [threadPair_zero, hg_out u hu_out, Walk.getVert_zero]
    · have hprev_lt : i - 1 < tLen G u y := by omega
      have hidx : i - 1 + 1 = i := by omega
      have hfst : (threadPair G u y i).1 = (threadPair G u y (i - 1)).2 := by
        conv_lhs => rw [← hidx]
        exact threadPair_fst_succ G hδ hu huy hprev_lt
      rw [hfst]
      set v := (threadPair G u y (i - 1)).2
      have hv_mem : v ∈ I := by
        simp only [I, List.mem_toFinset, threadInternals, List.mem_map, List.mem_range]
        exact ⟨i - 1, hprev_lt, rfl⟩
      simp only [g, hv_mem, ↓reduceDIte]
      set j := (List.mem_map.mp (List.mem_toFinset.mp hv_mem)).choose
      have hj_spec := (List.mem_map.mp (List.mem_toFinset.mp hv_mem)).choose_spec
      have hj_lt : j < tLen G u y := List.mem_range.mp hj_spec.1
      have hj_eq : j = i - 1 := by
        rw [threadInternals, List.nodup_map_iff_inj_on List.nodup_range] at hnodup
        exact hnodup j (List.mem_range.mpr hj_lt) (i - 1) (List.mem_range.mpr hprev_lt) hj_spec.2
      rw [hj_eq, hidx]
  have hg_end : g (otherEnd G u y) = p.getVert (tLen G u y + 1) := by
    rw [hg_out _ hv_out, ← hp, Walk.getVert_length]
  have hg_adj_I : ∀ {a b : V}, G.Adj a b → a ∈ I →
      (cycleGraph (2 * k + 1)).Adj (g a) (g b) := by
    intro a b hab ha
    have ha_list : a ∈ threadInternals G u y := List.mem_toFinset.mp ha
    simp only [threadInternals, List.mem_map, List.mem_range] at ha_list
    obtain ⟨i, hi, hai⟩ := ha_list
    have ha2 : G.degree a = 2 := by rw [← hai]; exact hspec.2 i hi
    have hadj_prev : G.Adj (threadPair G u y i).1 a := by rw [← hai]; exact threadPair_adj G huy i
    obtain ⟨_, _, _, hnb⟩ := stepDeg2_of_deg2 G hadj_prev ha2
    have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr hab
    rw [hnb] at hb_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
    have hga : g a = p.getVert (i + 1) := by
      have := hg_vert (i + 1) (by omega)
      rwa [threadPair_fst_succ G hδ hu huy hi, hai] at this
    rcases hb_mem with rfl | hb_next
    · rw [hga, hg_vert i (by omega)]
      exact (p.adj_getVert_succ (by omega)).symm
    · have hb_eq : b = (threadPair G u y (i + 1)).2 := by
        rw [hb_next, threadPair_succ, show threadPair G u y i =
          ((threadPair G u y i).1, a) from Prod.ext rfl hai]
      rw [hga, hb_eq]
      have hgb : g (threadPair G u y (i + 1)).2 = p.getVert (i + 2) := by
        by_cases hlast : i + 1 = tLen G u y
        · rw [show (threadPair G u y (i + 1)).2 = otherEnd G u y by rw [otherEnd, hlast],
            hg_end, ← hlast]
        · have := hg_vert (i + 2) (by omega)
          rwa [threadPair_fst_succ G hδ hu huy (by omega)] at this
      rw [hgb]
      exact p.adj_getVert_succ (by omega)
  refine ⟨⟨g, fun {a b} hab => ?_⟩⟩
  by_cases ha : a ∈ I
  · exact hg_adj_I hab ha
  · by_cases hb : b ∈ I
    · exact (hg_adj_I hab.symm hb).symm
    · have ha' : a ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
      have hb' : b ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
      rw [hg_out a ha', hg_out b hb']
      exact f.map_rel (SimpleGraph.induce_adj.mpr hab)

/-- Construct the closed walk of length `tLen G u y + 1` along a loop-thread (`otherEnd G u y = u`),
and prove it is a cycle. -/
lemma loop_thread_isCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : ∀ v, 2 ≤ G.degree v)
    {u y : V} (hu : 3 ≤ G.degree u) (huy : G.Adj u y) (hloop : otherEnd G u y = u) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = tLen G u y + 1 := by
  have hspec := tLen_spec G hδ hu huy
  have hnodup := threadInternals_nodup G hδ hu huy
  have hs_ge2 : 2 ≤ tLen G u y := by
    by_contra hlt
    have : tLen G u y = 0 ∨ tLen G u y = 1 := by omega
    rcases this with h0 | h1
    · rw [otherEnd, h0, threadPair_zero] at hloop
      exact G.ne_of_adj huy hloop.symm
    · have hne := threadPair_snd_ne_fst G hδ hu huy (i := 0) (by omega)
      rw [threadPair_zero] at hne
      rw [otherEnd, h1] at hloop
      exact hne hloop
  -- Build walk recursively from step i to (threadPair G u y (tLen G u y)).2
  have build : ∀ i ≤ tLen G u y,
      ∃ w : G.Walk (threadPair G u y i).1 (threadPair G u y (tLen G u y)).2,
      w.length = tLen G u y + 1 - i ∧
      w.support = (threadPair G u y i).1 ::
        ((List.range (tLen G u y - i)).map (fun j => (threadPair G u y (i + j)).2) ++
          [(threadPair G u y (tLen G u y)).2]) := by
    intro i hi
    induction hr : tLen G u y - i generalizing i with
    | zero =>
      have hieq : i = tLen G u y := by omega
      subst hieq
      refine ⟨Walk.cons (threadPair_adj G huy (tLen G u y)) .nil,
        by simp only [Walk.length_cons, Walk.length_nil]; omega, ?_⟩
      simp
    | succ r ih =>
      have hi_lt : i < tLen G u y := by omega
      have hr_eq : tLen G u y - (i + 1) = r := by omega
      obtain ⟨q, hq_len, hq_sup⟩ := ih (i + 1) (by omega) hr_eq
      have hfst : (threadPair G u y (i + 1)).1 = (threadPair G u y i).2 :=
        threadPair_fst_succ G hδ hu huy hi_lt
      let q' : G.Walk (threadPair G u y i).2 (threadPair G u y (tLen G u y)).2 := q.copy hfst rfl
      have hq'_len : q'.length = tLen G u y + 1 - (i + 1) := by
        rw [Walk.length_copy, hq_len]
      have hq'_sup : q'.support = (threadPair G u y i).2 ::
          ((List.range r).map (fun j => (threadPair G u y (i + 1 + j)).2) ++
            [(threadPair G u y (tLen G u y)).2]) := by
        rw [Walk.support_copy, hq_sup, hfst]
      refine ⟨Walk.cons (threadPair_adj G huy i) q', by simp [hq'_len]; omega, ?_⟩
      simp only [Walk.support_cons, hq'_sup, List.range_succ_eq_map, List.map_cons,
        List.map_map, Function.comp_def, List.cons_append, Nat.add_zero]
      congr 3
      refine List.map_congr_left fun j _ => ?_
      congr 2; omega
  obtain ⟨w0, hw0_len, hw0_sup⟩ := build 0 (Nat.zero_le _)
  have hw0_len' : w0.length = tLen G u y + 1 := by simpa using hw0_len
  have hw0_sup' : w0.support = u :: (threadInternals G u y ++ [otherEnd G u y]) := by
    simpa [threadPair_zero, threadInternals, otherEnd] using hw0_sup
  have hloop' : (threadPair G u y (tLen G u y)).2 = u := hloop
  let c : G.Walk u u := w0.copy (congrArg Prod.fst (threadPair_zero G u y)) hloop'
  have hc_len : c.length = tLen G u y + 1 := by
    change (w0.copy _ _).length = _
    rw [Walk.length_copy, hw0_len']
  have hc_sup : c.support = u :: (threadInternals G u y ++ [u]) := by
    change (w0.copy _ _).support = _
    rw [Walk.support_copy, hw0_sup', hloop]
  refine ⟨c, ?_, hc_len⟩
  rw [Walk.isCycle_def]
  have hne_u : u ∉ threadInternals G u y := by
    simp only [threadInternals, List.mem_map, List.mem_range]
    rintro ⟨j, hj, heq⟩
    have := hspec.2 j hj; rw [heq] at this; omega
  have htail_nodup : c.support.tail.Nodup := by
    rw [hc_sup, List.tail_cons, List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton u, fun x hx z hz => ?_⟩
    rw [List.mem_singleton] at hz
    subst hz
    exact fun h => hne_u (h ▸ hx)
  have hne_nil : c ≠ Walk.nil := by
    intro h; rw [h] at hc_len; simp at hc_len
  -- IsTrail follows from support.tail.Nodup and length ≥ 3!
  have htrail : c.IsTrail := by
    have hedges_get : ∀ {a b : V} (p : G.Walk a b) (i : ℕ) (hi : i < p.length),
        p.edges[i]'(by rw [Walk.length_edges]; exact hi) = s(p.getVert i, p.getVert (i + 1)) := by
      intro a b p
      induction p with
      | nil => intro i hi; simp at hi
      | @cons x y z hxy q ih =>
        intro i hi
        cases i with
        | zero => simp
        | succ i =>
          simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
          exact ih i (by simpa using hi)
    rw [Walk.isTrail_def]
    have hlen_ge3 : 3 ≤ c.length := by omega
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha_lt : a.val < c.length := Walk.length_edges c ▸ a.isLt
    have hb_lt : b.val < c.length := Walk.length_edges c ▸ b.isLt
    have hge_a : c.edges[a.val]'a.isLt = s(c.getVert a.val, c.getVert (a.val + 1)) :=
      hedges_get c a.val ha_lt
    have hge_b : c.edges[b.val]'b.isLt = s(c.getVert b.val, c.getVert (b.val + 1)) :=
      hedges_get c b.val hb_lt
    have hab' : s(c.getVert a.val, c.getVert (a.val + 1)) = s(c.getVert b.val, c.getVert (b.val + 1)) :=
      hge_a.symm.trans (hab.trans hge_b)
    rw [Sym2.eq_iff] at hab'
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hget_tail : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hml : m ≤ c.length),
        c.support.tail[m - 1]'(by omega) = c.getVert m := by
      intro m hm1 hml
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert c]
      congr 1; omega
    have htail_inj : ∀ m₁ m₂, 1 ≤ m₁ → m₁ ≤ c.length → 1 ≤ m₂ → m₂ ≤ c.length →
        c.getVert m₁ = c.getVert m₂ → m₁ = m₂ := by
      intro m₁ m₂ h1 h1' h2 h2' heq
      have hm1_lt : m₁ - 1 < c.support.tail.length := by omega
      have hm2_lt : m₂ - 1 < c.support.tail.length := by omega
      have hidx : (⟨m₁ - 1, hm1_lt⟩ : Fin c.support.tail.length) = ⟨m₂ - 1, hm2_lt⟩ :=
        (List.nodup_iff_injective_getElem.mp htail_nodup)
          ((hget_tail m₁ h1 h1').trans (heq.trans (hget_tail m₂ h2 h2').symm))
      have hval := congrArg Fin.val hidx
      dsimp only at hval
      omega
    rcases hab' with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by have := htail_inj (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) (by omega) h2; omega)
    · exfalso
      by_cases ha0 : a.val = 0
      · have h0 : c.getVert 0 = c.getVert c.length := by simp
        rw [ha0, h0] at h1
        have hbl : b.val + 1 = c.length :=
          (htail_inj c.length (b.val + 1) (by omega) le_rfl (by omega) (by omega) h1).symm
        have h2' : c.getVert 1 = c.getVert b.val := by simpa [ha0] using h2
        have hb1 : b.val = 1 :=
          (htail_inj 1 b.val le_rfl (by omega) (by omega) (by omega) h2').symm
        omega
      · by_cases hb0 : b.val = 0
        · have h0 : c.getVert 0 = c.getVert c.length := by simp
          rw [hb0, h0] at h2
          have hal : a.val + 1 = c.length :=
            htail_inj (a.val + 1) c.length (by omega) (by omega) (by omega) le_rfl h2
          have h1' : c.getVert a.val = c.getVert 1 := by simpa [hb0] using h1
          have ha1 : a.val = 1 :=
            htail_inj a.val 1 (by omega) (by omega) le_rfl (by omega) h1'
          omega
        · have h1' := htail_inj a.val (b.val + 1) (by omega) (by omega) (by omega) (by omega) h1
          have h2' := htail_inj (a.val + 1) b.val (by omega) (by omega) (by omega) (by omega) h2
          omega
  exact ⟨htrail, hne_nil, htail_nodup⟩

/-! ### Main General Odd-Cycle Sparse Homomorphism Theorem -/

/-- **General Odd-Cycle Sparse Homomorphism Theorem:** For every `k ≥ 1`, every finite simple
graph `G` with odd girth at least `2 * k + 1` and maximum average degree
`mad(G) < (4 * k - 1) / (2 * k - 1)` admits a homomorphism to `cycleGraph (2 * k + 1)`. -/
theorem hom_odd_cycle_of_mad_lt_proof {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hodd : ∀ {v : V} (c : G.Walk v v), c.IsCycle → Odd c.length → 2 * k + 1 ≤ c.length)
    (hmad : ∀ S : Finset V, S.Nonempty →
      (2 * k - 1) * (2 * (G.induce (S : Set V)).edgeFinset.card) < (4 * k - 1) * S.card) :
    Nonempty (G →g cycleGraph (2 * k + 1)) := by
  classical
  -- Induct on Fintype.card V over all finite types (via Fin n / induced subgraphs of G!)
  suffices hsub : ∀ (S : Finset V),
      Nonempty (G.induce (S : Set V) →g cycleGraph (2 * k + 1)) by
    obtain ⟨f⟩ := hsub Finset.univ
    exact ⟨⟨fun v => f ⟨v, Finset.mem_univ v⟩, fun {u v} hab => f.map_rel hab⟩⟩
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    let H := G.induce (S : Set V)
    have hIH : ∀ T : Finset {v : V // v ∈ (S : Set V)}, T.card < S.card →
        Nonempty (H.induce (T : Set {v : V // v ∈ (S : Set V)}) →g cycleGraph (2 * k + 1)) := by
      intro T hT
      let S' : Finset V := T.image Subtype.val
      have hS'_card : S'.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
      obtain ⟨f⟩ := ih S'.card (by omega) S' rfl
      exact ⟨⟨fun ⟨x, hx⟩ => f ⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩,
        fun {a b} hab => f.map_rel hab⟩⟩
    have hoddH : ∀ {v : {v : V // v ∈ (S : Set V)}} (c : H.Walk v v),
        c.IsCycle → Odd c.length → 2 * k + 1 ≤ c.length :=
      oddGirth_induce G (S : Set V) hodd
    by_cases hemp : S = ∅
    · subst hemp
      exact ⟨⟨fun x => absurd x.2 (Finset.notMem_empty _), fun {a} => absurd a.2 (Finset.notMem_empty _)⟩⟩
    have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
    have hcard_coe : Fintype.card {v : V // v ∈ (S : Set V)} = S.card := by simp
    -- Case 1: H is disconnected -> colour each connected component strictly smaller than S
    by_cases hconn : H.Connected
    · -- Case 2: Some vertex has degree ≤ 1 -> delete it and extend!
      by_cases hdeg1 : ∃ v : {v : V // v ∈ (S : Set V)}, H.degree v ≤ 1
      · obtain ⟨v, hv1⟩ := hdeg1
        let T : Finset {v : V // v ∈ (S : Set V)} := Finset.univ.erase v
        have hTcard : T.card < S.card := by
          dsimp only [T]
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard_coe]
          have : 0 < S.card := hSne.card_pos; omega
        obtain ⟨f⟩ := hIH T hTcard
        have hex_col : ∃ col : Fin (2 * k + 1), ∀ (u : {v : V // v ∈ (S : Set V)}) (hvu : H.Adj v u),
            (cycleGraph (2 * k + 1)).Adj col
              (f ⟨u, Finset.mem_erase.mpr ⟨(H.ne_of_adj hvu).symm, Finset.mem_univ u⟩⟩) := by
          by_cases hnb : (H.neighborFinset v).Nonempty
          · obtain ⟨w, hw⟩ := hnb
            have hvw : H.Adj v w := (H.mem_neighborFinset v w).mp hw
            have hwnv : w ∈ T := Finset.mem_erase.mpr ⟨(H.ne_of_adj hvw).symm, Finset.mem_univ w⟩
            let c0 : Fin (2 * k + 1) :=
              ⟨((f ⟨w, hwnv⟩).val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
            refine ⟨c0, fun u hvu => ?_⟩
            have huw : u = w := by
              by_contra hne
              have hsub2 : ({w, u} : Finset _) ⊆ H.neighborFinset v := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with hzw | hzu
                · exact hzw ▸ hw
                · exact hzu ▸ (H.mem_neighborFinset v u).mpr hvu
              have := Finset.card_le_card hsub2
              rw [Finset.card_pair (Ne.symm hne), H.card_neighborFinset_eq_degree] at this; omega
            rcases huw with rfl
            exact ((cycleGraph_odd_adj_iff hk).mpr (Or.inl rfl)).symm
          · refine ⟨0, fun u hvu => absurd ⟨u, (H.mem_neighborFinset v u).mpr hvu⟩ hnb⟩
        obtain ⟨col, hcol⟩ := hex_col
        refine ⟨⟨fun x => if hx : x = v then col else
            f ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩, fun {a b} hab => ?_⟩⟩
        by_cases hav : a = v
        · rcases hav with rfl
          have hbv : b ≠ a := (H.ne_of_adj hab).symm
          simp only [↓reduceDIte, hbv]
          exact hcol b hab
        · by_cases hbv : b = v
          · rcases hbv with rfl
            simp only [↓reduceDIte, hav]
            exact (hcol a hab.symm).symm
          · simp only [hav, hbv, ↓reduceDIte]
            exact f.map_rel (SimpleGraph.induce_adj.mpr hab)
      · push Not at hdeg1
        have hδ : ∀ v, 2 ≤ H.degree v := fun v => by have := hdeg1 v; omega
        -- Case 3: V3 H is empty -> H is connected 2-regular, hence isomorphic to cycleGraph |S|!
        by_cases hV3 : (V3 H).Nonempty
        · -- Now H is connected, δ(H) ≥ 2, V3 H nonempty!
          -- Check if any thread is a loop-thread (otherEnd = u):
          by_cases hloop : ∃ u ∈ V3 H, ∃ y, H.Adj u y ∧ otherEnd H u y = u
          · obtain ⟨u, huV3, y, huy, hlu⟩ := hloop
            have hu3 : 3 ≤ H.degree u := (mem_V3 H).mp huV3
            obtain ⟨cyc, hcyc, hcyclen⟩ := loop_thread_isCycle H hδ hu3 huy hlu
            have hpar : Even (tLen H u y + 1) ∨ 2 * k + 1 ≤ tLen H u y + 1 := by
              rcases Nat.even_or_odd (tLen H u y + 1) with hev | hodd_len
              · exact Or.inl hev
              · exact Or.inr (hcyclen ▸ hoddH cyc hcyc (hcyclen.symm ▸ hodd_len))
            have hpos : 1 ≤ tLen H u y := by
              by_contra h0
              have : tLen H u y = 0 := by omega
              rw [otherEnd, this, threadPair_zero] at hlu
              exact H.ne_of_adj huy hlu.symm
            let I := (threadInternals H u y).toFinset
            have hIne : I.Nonempty := by
              refine ⟨(threadPair H u y 0).2, List.mem_toFinset.mpr ?_⟩
              simp only [threadInternals, List.mem_map, List.mem_range]
              exact ⟨0, by omega, rfl⟩
            let T := Finset.univ \ I
            have hTcard : T.card < S.card := by
              have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
              rw [Finset.card_univ, hcard_coe] at h1
              have hIpos : 0 < I.card := hIne.card_pos
              change T.card + I.card = S.card at h1
              omega
            obtain ⟨f⟩ := hIH T hTcard
            have hu_out : u ∈ T := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huI => ?_⟩
              have := List.mem_toFinset.mp huI
              simp only [threadInternals, List.mem_map, List.mem_range] at this
              obtain ⟨j, hj, heq⟩ := this
              have := (tLen_spec H hδ hu3 huy).2 j hj; rw [heq] at this; omega
            have hv_out : otherEnd H u y ∈ T := hlu.symm ▸ hu_out
            have hwalk : WalkOfLen k (tLen H u y + 1) (f ⟨u, hu_out⟩) (f ⟨otherEnd H u y, hv_out⟩) := by
              have heq_f : f ⟨otherEnd H u y, hv_out⟩ = f ⟨u, hu_out⟩ := by
                congr 1; exact Subtype.ext hlu
              rw [heq_f]
              exact walkOfLen_self_of_even_or_ge hk hpar _
            exact extend_single_thread H hδ hu3 huy hpos f hu_out hv_out hwalk
          · push Not at hloop
            -- Check if any thread has length ≥ 2 * k - 1:
            by_cases hlong : ∃ u ∈ V3 H, ∃ y, H.Adj u y ∧ 2 * k - 1 ≤ tLen H u y
            · obtain ⟨u, huV3, y, huy, hge⟩ := hlong
              have hu3 : 3 ≤ H.degree u := (mem_V3 H).mp huV3
              have hpos : 1 ≤ tLen H u y := by omega
              let I := (threadInternals H u y).toFinset
              have hIne : I.Nonempty := by
                refine ⟨(threadPair H u y 0).2, List.mem_toFinset.mpr ?_⟩
                simp only [threadInternals, List.mem_map, List.mem_range]
                exact ⟨0, by omega, rfl⟩
              let T := Finset.univ \ I
              have hTcard : T.card < S.card := by
                have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
                rw [Finset.card_univ, hcard_coe] at h1
                have hIpos : 0 < I.card := hIne.card_pos
                change T.card + I.card = S.card at h1
                omega
              obtain ⟨f⟩ := hIH T hTcard
              have hV3_out : ∀ z, 3 ≤ H.degree z → z ∈ T := by
                intro z hz3
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzI => ?_⟩
                have := List.mem_toFinset.mp hzI
                simp only [threadInternals, List.mem_map, List.mem_range] at this
                obtain ⟨j, hj, heq⟩ := this
                have := (tLen_spec H hδ hu3 huy).2 j hj; rw [heq] at this; omega
              have hu_out : u ∈ T := hV3_out u hu3
              have hv_out : otherEnd H u y ∈ T := hV3_out _ (tLen_spec H hδ hu3 huy).1
              have hwalk : WalkOfLen k (tLen H u y + 1) (f ⟨u, hu_out⟩) (f ⟨otherEnd H u y, hv_out⟩) :=
                walkOfLen_of_ge hk (by omega) _ _
              exact extend_single_thread H hδ hu3 huy hpos f hu_out hv_out hwalk
            · push Not at hlong
              -- Every thread has tLen ≤ 2 * k - 2 and otherEnd ≠ u!
              -- Check if any u ∈ V3 H violates the thread-sum bound!
              by_cases hheavy : ∃ u ∈ V3 H,
                  (2 * k - 1) * H.degree u - (2 * k + 1) < ∑ y ∈ H.neighborFinset u, tLen H u y
              · obtain ⟨u, huV3, hsum_gt⟩ := hheavy
                have hu3 : 3 ≤ H.degree u := (mem_V3 H).mp huV3
                let X : Finset {v : V // v ∈ (S : Set V)} := {u}
                have hXsub : X ⊆ V3 H := Finset.singleton_subset_iff.mpr huV3
                let T := Finset.univ \ delSet H X
                have hu_del : u ∈ delSet H X := (mem_delSet H X).mpr (Or.inl (Finset.mem_singleton_self u))
                have hTcard : T.card < S.card := by
                  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (delSet H X))
                  rw [Finset.card_univ, hcard_coe] at h1
                  have hpos : 0 < (delSet H X).card := Finset.card_pos.mpr ⟨u, hu_del⟩
                  change T.card + (delSet H X).card = S.card at h1
                  omega
                obtain ⟨f⟩ := hIH T hTcard
                -- Every otherEnd H u y (for y ∈ N(u)) lies outside delSet H X!
                have hEnd_out : ∀ y ∈ H.neighborFinset u, otherEnd H u y ∈ T := by
                  intro y hy
                  have huy : H.Adj u y := (H.mem_neighborFinset u y).mp hy
                  have hne : otherEnd H u y ≠ u := hloop u huV3 y huy
                  have hdeg3 : 3 ≤ H.degree (otherEnd H u y) := (tLen_spec H hδ hu3 huy).1
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
                  rcases (mem_delSet H X).mp hmem with hXmem | ⟨u', hu'X, y', hu'y', hint⟩
                  · exact hne (Finset.mem_singleton.mp hXmem)
                  · simp only [threadInternals, List.mem_map, List.mem_range] at hint
                    obtain ⟨j, hj, heq⟩ := hint
                    have hu'3 : 3 ≤ H.degree u' := (mem_V3 H).mp (hXsub hu'X)
                    have := (tLen_spec H hδ hu'3 hu'y').2 j hj; rw [heq] at this; omega
                -- Forbidden colour set for u is the union over y ∈ N(u) of {col | ¬ WalkOfLen k (tLen u y + 1) col (f (otherEnd u y))}
                let bad : Finset (Fin (2 * k + 1)) :=
                  (H.neighborFinset u).biUnion (fun y =>
                    if hy : y ∈ H.neighborFinset u then
                      Finset.univ.filter (fun col =>
                        ¬ WalkOfLen k (tLen H u y + 1) (f ⟨otherEnd H u y, hEnd_out y hy⟩) col)
                    else ∅)
                have hbad_card : bad.card < 2 * k + 1 := by
                  have hle1 : bad.card ≤ ∑ y ∈ H.neighborFinset u,
                      (if hy : y ∈ H.neighborFinset u then
                        (Finset.univ.filter (fun col =>
                          ¬ WalkOfLen k (tLen H u y + 1) (f ⟨otherEnd H u y, hEnd_out y hy⟩) col)).card
                      else 0) := by
                    calc bad.card
                        ≤ ∑ y ∈ H.neighborFinset u,
                            (if hy : y ∈ H.neighborFinset u then
                              Finset.univ.filter (fun col =>
                                ¬ WalkOfLen k (tLen H u y + 1) (f ⟨otherEnd H u y, hEnd_out y hy⟩) col)
                            else ∅).card := Finset.card_biUnion_le
                      _ = _ := by
                        refine Finset.sum_congr rfl fun y hy => by simp [hy]
                  have hle2 : ∑ y ∈ H.neighborFinset u,
                      (if hy : y ∈ H.neighborFinset u then
                        (Finset.univ.filter (fun col =>
                          ¬ WalkOfLen k (tLen H u y + 1) (f ⟨otherEnd H u y, hEnd_out y hy⟩) col)).card
                      else 0) =
                      ∑ y ∈ H.neighborFinset u, (2 * k - 1 - tLen H u y) := by
                    refine Finset.sum_congr rfl fun y hy => ?_
                    simp only [hy, ↓reduceDIte]
                    have huy : H.Adj u y := (H.mem_neighborFinset u y).mp hy
                    have hlt := hlong u huV3 y huy
                    rw [card_not_walkOfLen hk (by omega : tLen H u y + 1 ≤ 2 * k)]
                    omega
                  have hsum_add :
                      (∑ y ∈ H.neighborFinset u, (2 * k - 1 - tLen H u y)) +
                        (∑ y ∈ H.neighborFinset u, tLen H u y) =
                      (2 * k - 1) * H.degree u := by
                    rw [← Finset.sum_add_distrib]
                    have hterm : ∀ y ∈ H.neighborFinset u,
                        (2 * k - 1 - tLen H u y) + tLen H u y = 2 * k - 1 := by
                      intro y hy
                      have hlt := hlong u huV3 y ((H.mem_neighborFinset u y).mp hy)
                      omega
                    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
                      H.card_neighborFinset_eq_degree, mul_comm]
                  omega
                obtain ⟨col, hcol⟩ := exists_color_avoiding bad hbad_card
                let c : {v : V // v ∈ (S : Set V)} → Fin (2 * k + 1) := fun v =>
                  if hv : v ∈ T then f ⟨v, hv⟩ else col
                refine extend_from_X H hδ X hXsub f c
                  (fun v hv => by have hv' : v ∈ T := hv; simp only [c, hv', ↓reduceDIte]) ?_
                intro u' hu'X y huy
                have hu'eq : u' = u := Finset.mem_singleton.mp hu'X
                rw [hu'eq] at huy ⊢
                have hy_nb : y ∈ H.neighborFinset u := (H.mem_neighborFinset u y).mpr huy
                have hu_notT : u ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hu_del
                have hcu : c u = col := by simp only [c, hu_notT, ↓reduceDIte]
                have hcEnd : c (otherEnd H u y) = f ⟨otherEnd H u y, hEnd_out y hy_nb⟩ := by
                  simp only [c, hEnd_out y hy_nb, ↓reduceDIte]
                rw [hcu, hcEnd]
                by_contra hnw
                apply hcol
                refine Finset.mem_biUnion.mpr ⟨y, hy_nb, ?_⟩
                simp only [hy_nb, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
                exact fun hw => hnw (walkOfLen_symm hw)
              · -- NO vertex in V3 H is heavy: derive contradiction with mad < (4k - 1)/(2k - 1)!
                exfalso
                push Not at hheavy
                have hbound_sum : ∑ u ∈ V3 H, ∑ y ∈ H.neighborFinset u, tLen H u y +
                    (2 * k + 1) * (V3 H).card ≤ (2 * k - 1) * ∑ u ∈ V3 H, H.degree u := by
                  have hterm : ∀ u ∈ V3 H,
                      (∑ y ∈ H.neighborFinset u, tLen H u y) + (2 * k + 1) ≤ (2 * k - 1) * H.degree u := by
                    intro u hu
                    have hu3 : 3 ≤ H.degree u := (mem_V3 H).mp hu
                    have hle := hheavy u hu
                    have hge : 2 * k + 1 ≤ (2 * k - 1) * H.degree u := by
                      calc 2 * k + 1 ≤ (2 * k - 1) * 3 := by omega
                        _ ≤ (2 * k - 1) * H.degree u := Nat.mul_le_mul_left _ hu3
                    omega
                  have hsum := Finset.sum_le_sum hterm
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm (V3 H).card,
                    ← Finset.mul_sum] at hsum
                  exact hsum
                have hV2_eq := two_mul_card_V2_eq_sum_tLen H hconn hδ hV3
                have hdeg_split : ∑ v, H.degree v = 2 * (V2 H).card + ∑ u ∈ V3 H, H.degree u := by
                  rw [← union_V2_V3 H hδ, Finset.sum_union (disjoint_V2_V3 H)]
                  have hV2_sum : ∑ v ∈ V2 H, H.degree v = 2 * (V2 H).card := by
                    rw [Finset.sum_congr rfl (fun v hv => (mem_V2 H).mp hv),
                      Finset.sum_const, smul_eq_mul, mul_comm]
                  rw [hV2_sum]
                have hS_ge : 3 * (V3 H).card ≤ ∑ u ∈ V3 H, H.degree u := by
                  have hsum := Finset.sum_le_sum (s := V3 H) (f := fun _ => 3)
                    (g := fun u => H.degree u) (fun u hu => (mem_V3 H).mp hu)
                  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum
                  exact hsum
                have hcard_V : (V2 H).card + (V3 H).card = S.card := by
                  rw [card_V2_add_card_V3 H hδ, hcard_coe]
                have hE_eq : 2 * H.edgeFinset.card = ∑ v, H.degree v :=
                  H.sum_degrees_eq_twice_card_edges.symm
                have hmad_S := hmad S hSne
                set v2 := (V2 H).card
                set v3 := (V3 H).card
                set D3 := ∑ u ∈ V3 H, H.degree u
                have h2v2 : 2 * v2 + (2 * k + 1) * v3 ≤ (2 * k - 1) * D3 := by
                  rw [hV2_eq]; exact hbound_sum
                have hE_lt : (2 * k - 1) * (2 * v2 + D3) < (4 * k - 1) * (v2 + v3) := by
                  rw [← hdeg_split, ← hE_eq, hcard_V]
                  exact hmad_S
                have hmul1 : 2 * ((2 * k - 1) * (2 * v2 + D3)) < 2 * ((4 * k - 1) * (v2 + v3)) := by
                  omega
                have hD3_ge : (2 * k - 1) * (3 * v3) ≤ (2 * k - 1) * D3 :=
                  Nat.mul_le_mul_left _ hS_ge
                have hlin1 : 2 * ((2 * k - 1) * (2 * v2 + D3)) =
                    (8 * k - 4) * v2 + (2 * k - 1) * D3 + (2 * k - 1) * D3 := by
                  have h1 : 2 * ((2 * k - 1) * 2) = 8 * k - 4 := by omega
                  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc, h1,
                    Nat.two_mul, Nat.add_assoc]
                have hlin2 : 2 * ((4 * k - 1) * (v2 + v3)) =
                    (8 * k - 2) * v2 + (8 * k - 2) * v3 := by
                  have h1 : 2 * (4 * k - 1) = 8 * k - 2 := by omega
                  rw [← Nat.mul_assoc, h1, Nat.mul_add]
                have hlin3 : (8 * k - 4) * v2 + 2 * v2 = (8 * k - 2) * v2 := by
                  have h1 : 8 * k - 4 + 2 = 8 * k - 2 := by omega
                  rw [← Nat.add_mul, h1]
                have hlin4 : (2 * k + 1) * v3 + (2 * k - 1) * (3 * v3) = (8 * k - 2) * v3 := by
                  have h1 : (2 * k + 1) + (2 * k - 1) * 3 = 8 * k - 2 := by omega
                  rw [← Nat.mul_assoc, ← Nat.add_mul, h1]
                omega
        · -- V3 H is empty: every vertex of H has degree 2!
          rw [Finset.not_nonempty_iff_eq_empty] at hV3
          have hreg2 : H.IsRegularOfDegree 2 := by
            intro v
            have hge2 := hδ v
            have hlt3 : H.degree v < 3 := by
              by_contra hge3
              have : v ∈ V3 H := (mem_V3 H).mpr (by omega)
              rw [hV3] at this; exact Finset.notMem_empty v this
            omega
          obtain ⟨iso⟩ := iso_cycleGraph_of_connected_two_regular H hconn hreg2
          have hcard_ge3 : 3 ≤ Fintype.card {v : V // v ∈ (S : Set V)} := by
            obtain ⟨v0⟩ := hconn.nonempty
            have hsub : insert v0 (H.neighborFinset v0) ⊆ Finset.univ := Finset.subset_univ _
            have hv0_not : v0 ∉ H.neighborFinset v0 := fun h => H.loopless.irrefl v0 ((H.mem_neighborFinset _ _).mp h)
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hv0_not, H.card_neighborFinset_eq_degree,
              hreg2 v0, Finset.card_univ] at this
            omega
          have hpar : Even (Fintype.card {v : V // v ∈ (S : Set V)}) ∨
              2 * k + 1 ≤ Fintype.card {v : V // v ∈ (S : Set V)} := by
            rcases Nat.even_or_odd (Fintype.card {v : V // v ∈ (S : Set V)}) with hev | hodd_m
            · exact Or.inl hev
            · right
              have hcyc_ex : ∀ (m : ℕ), 3 ≤ m →
                  ∃ v0 : Fin m, ∃ c : (cycleGraph m).Walk v0 v0, c.IsCycle ∧ c.length = m := by
                intro m hm
                obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
                exact ⟨0, cycleGraph.cycle d, cycleGraph.isCycle_cycle, cycleGraph.length_cycle⟩
              obtain ⟨v0, c1, hc1, hc1_len⟩ := hcyc_ex _ hcard_ge3
              let c0 := c1.map iso.symm.toHom
              have hc0_cyc : c0.IsCycle := hc1.map iso.symm.injective
              have hc0_len : c0.length = Fintype.card {v : V // v ∈ (S : Set V)} := by
                simp only [c0, Walk.length_map, hc1_len]
              exact hc0_len ▸ hoddH c0 hc0_cyc (hc0_len.symm ▸ hodd_m)
          obtain ⟨f⟩ := hom_cycleGraph_odd_of_even_or_ge hk hcard_ge3 hpar
          exact ⟨f.comp iso.toHom⟩
    · -- H is disconnected: colour each connected component strictly smaller than S!
      have hcomp_lt : ∀ C : H.ConnectedComponent,
          (Finset.univ.filter (fun x : {v : V // v ∈ (S : Set V)} => H.connectedComponentMk x = C)).card < S.card := by
        intro C
        have hne_univ : (Finset.univ.filter (fun x => H.connectedComponentMk x = C)) ≠ Finset.univ := by
          intro heq
          apply hconn
          obtain ⟨x0, hx0⟩ := C.exists_rep
          have hx0' : H.connectedComponentMk x0 = C := hx0
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨x0, fun x => SimpleGraph.ConnectedComponent.eq.mp ?_⟩
          have hx_mem : x ∈ Finset.univ.filter (fun y => H.connectedComponentMk y = C) :=
            heq.symm ▸ Finset.mem_univ x
          rw [hx0', (Finset.mem_filter.mp hx_mem).2]
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne_univ⟩)
        rwa [Finset.card_univ, hcard_coe] at hlt
      have hcomp_hom : ∀ C : H.ConnectedComponent,
          ∃ f : C → Fin (2 * k + 1), ∀ a b, C.toSimpleGraph.Adj a b →
            (cycleGraph (2 * k + 1)).Adj (f a) (f b) := by
        intro C
        let TC := Finset.univ.filter (fun x : {v : V // v ∈ (S : Set V)} => H.connectedComponentMk x = C)
        obtain ⟨f⟩ := hIH TC (hcomp_lt C)
        refine ⟨fun ⟨x, hx⟩ => f ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩,
          fun a b hab => f.map_rel hab⟩
      choose f hf using hcomp_hom
      have htrans : ∀ {C₁ C₂ : H.ConnectedComponent} (h : C₁ = C₂)
          (x : {v : V // v ∈ (S : Set V)}) (hx : x ∈ C₁.supp),
          f C₁ ⟨x, hx⟩ = f C₂ ⟨x, h ▸ hx⟩ := by
        rintro _ _ rfl _ _; rfl
      refine ⟨⟨fun x => f (H.connectedComponentMk x) ⟨x, rfl⟩, fun {a b} hab => ?_⟩⟩
      have hEq : H.connectedComponentMk b = H.connectedComponentMk a :=
        SimpleGraph.ConnectedComponent.eq.mpr ⟨Walk.cons hab.symm .nil⟩
      rw [htrans hEq b rfl]
      exact hf (H.connectedComponentMk a) ⟨a, rfl⟩
        ⟨b, hEq ▸ (rfl : b ∈ (H.connectedComponentMk b).supp)⟩ hab

end PentagonThreeCycle
