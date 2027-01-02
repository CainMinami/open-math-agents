import FormalConjectures.Wikipedia.LinearArboricityConjecture

/-
# Reduction of the Linear Arboricity Conjecture via Connected-Component, Low-Degree, and Forest Elimination

Unconditionally proves in `main`:
1. Reduction to concrete `Fin n` graphs via isomorphism pullback (`hasLFD_of_iso`).
2. Connected-component decomposition (`hasLFD_of_connectedComponents`): decomposing each
   connected component into `≤ (Δ + 2) / 2` linear forests yields a global decomposition.
3. Unconditional closure of all connected graphs with `maxDegree ≤ 2` (`hasLFD_of_maxDegree_le_two`).
4. Unconditional closure of all finite forests (`G.IsAcyclic`, Akiyama-Exoo-Harary 1980,
   `hasLFD_of_isAcyclic`) via leaf-edge induction.

Splits the remaining connected non-acyclic graphs on `Fin n` with `3 ≤ G.maxDegree` into:
- `H1`: Complete graphs `K_n` (`4 ≤ n`, Walecki 1892 / Akiyama-Exoo-Harary 1980).
- `H2`: Complete bipartite graphs `K_{a, b}` (`G.Connected`, `3 ≤ G.maxDegree`,
  Akiyama-Exoo-Harary 1980).
- `H3`: The open core: connected, non-acyclic, non-complete, non-complete-bipartite graphs on
  `Fin n` with `3 ≤ G.maxDegree`.
-/

open SimpleGraph LinearArboricityConjecture

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5

/-- Complete graphs `K_n` with `4 ≤ n` (Walecki 1892 / Akiyama-Exoo-Harary 1980). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n → (∀ u v : Fin n, u ≠ v → G.Adj u v) →
      linearArboricity G ≤ (G.maxDegree + 2) / 2

/-- Complete bipartite graphs `K_{a, b}` with `3 ≤ max a b` (Akiyama-Exoo-Harary 1980). -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 3 ≤ G.maxDegree →
    (∃ S : Finset (Fin n), ∀ u v : Fin n, G.Adj u v ↔ (u ∈ S ↔ v ∉ S)) →
      linearArboricity G ≤ (G.maxDegree + 2) / 2

/-- Open core: connected non-acyclic graphs on `Fin n` with `3 ≤ G.maxDegree` that are neither
complete nor complete bipartite. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → ¬ G.IsAcyclic → 3 ≤ G.maxDegree →
    ¬ (∀ u v : Fin n, u ≠ v → G.Adj u v) →
    ¬ (∃ S : Finset (Fin n), ∀ u v : Fin n, G.Adj u v ↔ (u ∈ S ↔ v ∉ S)) →
      linearArboricity G ≤ (G.maxDegree + 2) / 2

lemma ncard_neighborSet_eq_degree_r5 {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

lemma hasLFD_mono_r5 {V : Type} {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasLinearForestDecomposition G k₁) : HasLinearForestDecomposition G k₂ := by
  rcases h with ⟨D, hD, hpart⟩
  refine ⟨fun i => if hi : i.1 < k₁ then D ⟨i.1, hi⟩ else ⊥, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hD ⟨i.1, hi⟩
    · exact ⟨isLinearForest_bot, bot_le⟩
  · intro u v
    constructor
    · intro huv
      obtain ⟨j, hj, huniq⟩ := (hpart u v).mp huv
      refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
      · simp [j.2, hj]
      · intro i hi
        by_cases hlt : i.1 < k₁
        · simp only [hlt, ↓reduceDIte] at hi
          have heq : (⟨i.1, hlt⟩ : Fin k₁) = j := huniq ⟨i.1, hlt⟩ hi
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · simp only [hlt, ↓reduceDIte] at hi
          exact False.elim hi
    · rintro ⟨i, hi, -⟩
      by_cases hlt : i.1 < k₁
      · simp only [hlt, ↓reduceDIte] at hi
        exact (hD ⟨i.1, hlt⟩).2 hi
      · simp only [hlt, ↓reduceDIte] at hi
        exact False.elim hi

lemma hasLFD_of_single_edges_r5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ k : ℕ, HasLinearForestDecomposition G k := by
  classical
  let e := (Fintype.equivFin G.edgeFinset).symm
  refine ⟨Fintype.card G.edgeFinset, fun i => SimpleGraph.fromEdgeSet {(e i).1}, ?_, ?_⟩
  · intro i
    let ed : Sym2 V := (e i).1
    have hed_mem : ed ∈ G.edgeFinset := (e i).2
    have hnot_diag : ¬ ed.IsDiag := G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hed_mem)
    have hsub : SimpleGraph.fromEdgeSet {ed} ≤ G := by
      intro u v huv
      rw [fromEdgeSet_adj] at huv
      have hmem : s(u, v) ∈ G.edgeSet := by
        rw [Set.mem_singleton_iff.mp huv.1]
        exact mem_edgeFinset.mp hed_mem
      exact hmem
    refine ⟨⟨?_, ?_⟩, hsub⟩
    · intro v c hc
      have h3 : 3 ≤ c.length := hc.three_le_length
      have hnd := hc.isTrail.edges_nodup
      have hlen_e : c.edges.length = c.length := c.length_edges
      have h0 : c.edges[0]'(by omega) ∈ c.edges := List.getElem_mem _
      have h1 : c.edges[1]'(by omega) ∈ c.edges := List.getElem_mem _
      have he0 : c.edges[0]'(by omega) = ed := by
        have hadj := c.edges_subset_edgeSet h0
        dsimp only at hadj
        rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff] at hadj
        exact Set.mem_singleton_iff.mp hadj.1
      have he1 : c.edges[1]'(by omega) = ed := by
        have hadj := c.edges_subset_edgeSet h1
        dsimp only at hadj
        rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff] at hadj
        exact Set.mem_singleton_iff.mp hadj.1
      have hne : c.edges[0]'(by omega) ≠ c.edges[1]'(by omega) := by
        intro hEq
        have := (List.Nodup.getElem_inj_iff hnd).mp hEq
        omega
      exact hne (he0.trans he1.symm)
    · intro v
      have hle1 : ((SimpleGraph.fromEdgeSet {ed}).neighborSet v).ncard ≤ 1 := by
        by_cases hne : (SimpleGraph.fromEdgeSet {ed}).neighborSet v = ∅
        · rw [hne]; simp
        · obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
          have hsing : (SimpleGraph.fromEdgeSet {ed}).neighborSet v ⊆ {w₀} := by
            intro w hw
            rw [mem_neighborSet, fromEdgeSet_adj, Set.mem_singleton_iff] at hw hw₀
            have heq : s(v, w) = s(v, w₀) := hw.1.trans hw₀.1.symm
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, hww⟩ | ⟨_, hwv⟩
            · exact Set.mem_singleton_iff.mpr hww
            · exact absurd hwv.symm hw.2
          calc ((SimpleGraph.fromEdgeSet {ed}).neighborSet v).ncard
              ≤ ({w₀} : Set V).ncard := Set.ncard_le_ncard hsing (Set.finite_singleton w₀)
            _ = 1 := Set.ncard_singleton w₀
      exact le_trans hle1 (by omega)
  · intro u v
    constructor
    · intro huv
      have hmem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
      let i : Fin (Fintype.card G.edgeFinset) := (Fintype.equivFin G.edgeFinset) ⟨s(u, v), hmem⟩
      refine ⟨i, ?_, ?_⟩
      · dsimp only
        rw [fromEdgeSet_adj, Set.mem_singleton_iff]
        refine ⟨?_, G.ne_of_adj huv⟩
        simp [e, i]
      · intro j hj
        rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hj
        have hsub_eq : (e j : G.edgeFinset) = ⟨s(u, v), hmem⟩ := Subtype.ext hj.1.symm
        have := congrArg (Fintype.equivFin G.edgeFinset) hsub_eq
        simpa [e, i] using this
    · rintro ⟨i, hi, -⟩
      rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hi
      have hmem : (e i).1 ∈ G.edgeSet := mem_edgeFinset.mp (e i).2
      rw [← hi.1] at hmem
      exact hmem

lemma hasLFD_of_le_linearArboricity_r5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : linearArboricity G ≤ k) :
    HasLinearForestDecomposition G k := by
  have hne : {m | HasLinearForestDecomposition G m}.Nonempty := hasLFD_of_single_edges_r5 G
  have hmem : HasLinearForestDecomposition G (linearArboricity G) := Nat.sInf_mem hne
  exact hasLFD_mono_r5 hk hmem

lemma hasLFD_of_iso_r5 {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G ≃g H) {k : ℕ} (hH : HasLinearForestDecomposition H k) :
    HasLinearForestDecomposition G k := by
  rcases hH with ⟨D, hD, hpart⟩
  refine ⟨fun i => (D i).comap e, ?_, ?_⟩
  · intro i
    refine ⟨⟨(hD i).1.1.of_comap e.toEquiv.toEmbedding, ?_⟩, ?_⟩
    · intro v
      have himg : (e : V → W) '' ((D i).comap e).neighborSet v = (D i).neighborSet (e v) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hy
          refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          change (D i).Adj (e v) (e (e.symm y))
          simpa using hy
      dsimp only
      rw [← Set.ncard_image_of_injective _ e.injective, himg]
      exact (hD i).1.2 (e v)
    · intro u v huv
      exact e.map_rel_iff.mp ((hD i).2 huv)
  · intro u v
    rw [← e.map_rel_iff, hpart (e u) (e v)]
    rfl

lemma maxDegree_iso_r5 {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    H.maxDegree = G.maxDegree := by
  apply le_antisymm
  · apply H.maxDegree_le_of_forall_degree_le
    intro w
    have hdeg : H.degree w = G.degree (e.symm w) := by
      have := e.symm.degree_eq w
      exact this.symm
    rw [hdeg]
    exact G.degree_le_maxDegree (e.symm w)
  · apply G.maxDegree_le_of_forall_degree_le
    intro v
    have hdeg : G.degree v = H.degree (e v) := (e.degree_eq v).symm
    rw [hdeg]
    exact H.degree_le_maxDegree (e v)

lemma hasLFD_of_connectedComponents_r5 {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (hcomp : ∀ C : G.ConnectedComponent, HasLinearForestDecomposition (G.induce C.supp) k) :
    HasLinearForestDecomposition G k := by
  classical
  choose DC hDC_lf hDC_part using hcomp
  let D : Fin k → SimpleGraph (Fin n) := fun i =>
    { Adj := fun u v =>
        ∃ (C : G.ConnectedComponent) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
          (DC C i).Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨C, hu, hv, hadj⟩ => ⟨C, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun u ⟨C, hu, _, hadj⟩ => (DC C i).loopless.irrefl ⟨u, hu⟩ hadj⟩ }
  refine ⟨D, ?_, ?_⟩
  · intro i
    have hsub : D i ≤ G := by
      intro u v ⟨C, hu, hv, hadj⟩
      exact (hDC_lf C i).2 hadj
    refine ⟨⟨?_, ?_⟩, hsub⟩
    · -- Acyclic: lift any cycle in D i to its connected component
      intro v c hc
      have liftWalk : ∀ (C : G.ConnectedComponent) {x y : Fin n} (p : (D i).Walk x y)
          (hx : x ∈ C.supp) (hy : y ∈ C.supp),
          ∃ q : (DC C i).Walk ⟨x, hx⟩ ⟨y, hy⟩,
            q.support.map Subtype.val = p.support ∧
            q.edges.map (Sym2.map Subtype.val) = p.edges := by
        intro C x y p
        induction p with
        | nil =>
          intro hx hy
          refine ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
        | @cons a b z hab p ih =>
          intro ha hz
          rcases hab with ⟨C', ha', hb', hadj⟩
          have hCC : C' = C := by
            have h1 : G.connectedComponentMk a = C' := ha'
            have h2 : G.connectedComponentMk a = C := ha
            exact h1.symm.trans h2
          subst hCC
          obtain ⟨q, hq_sup, hq_ed⟩ := ih hb' hz
          refine ⟨SimpleGraph.Walk.cons hadj q, ?_, ?_⟩
          · simp [hq_sup]
          · simp [hq_ed]
      have hv_mem : v ∈ (G.connectedComponentMk v).supp := rfl
      obtain ⟨q, hq_sup, hq_ed⟩ := liftWalk (G.connectedComponentMk v) c hv_mem hv_mem
      have hq_cyc : q.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨⟨?_⟩, ?_, ?_⟩
        · have hnd_e : (q.edges.map (Sym2.map Subtype.val)).Nodup := by
            rw [hq_ed]
            exact hc.isTrail.edges_nodup
          exact List.Nodup.of_map _ hnd_e
        · intro hnil
          subst hnil
          have hlen := congrArg List.length hq_sup
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => simp at hlen
        · have htail : q.support.tail.map Subtype.val = c.support.tail := by
            rw [List.map_tail, hq_sup]
          have hnd_t : (q.support.tail.map Subtype.val).Nodup := by
            rw [htail]
            exact hc.support_nodup
          exact List.Nodup.of_map _ hnd_t
      exact (hDC_lf (G.connectedComponentMk v) i).1.1 q hq_cyc
    · -- Neighbor set cardinality ≤ 2
      intro v
      let C := G.connectedComponentMk v
      have hv_mem : v ∈ C.supp := rfl
      have hsub_img : (D i).neighborSet v ⊆ Subtype.val '' (DC C i).neighborSet ⟨v, hv_mem⟩ := by
        intro w hw
        rcases hw with ⟨C', hv', hw', hadj⟩
        have hCC : C' = C := by
          have h1 : G.connectedComponentMk v = C' := hv'
          exact h1.symm
        subst hCC
        exact ⟨⟨w, hw'⟩, hadj, rfl⟩
      calc ((D i).neighborSet v).ncard
          ≤ (Subtype.val '' (DC C i).neighborSet ⟨v, hv_mem⟩).ncard :=
            Set.ncard_le_ncard hsub_img (Set.toFinite _)
        _ ≤ ((DC C i).neighborSet ⟨v, hv_mem⟩).ncard := Set.ncard_image_le (Set.toFinite _)
        _ ≤ 2 := (hDC_lf C i).1.2 ⟨v, hv_mem⟩
  · intro u v
    constructor
    · intro huv
      have hu_mem : u ∈ (G.connectedComponentMk u).supp := rfl
      have hv_mem : v ∈ (G.connectedComponentMk u).supp := ConnectedComponent.eq.mpr huv.symm.reachable
      have huvC : (G.induce (G.connectedComponentMk u).supp).Adj ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ := huv
      obtain ⟨i, hi, huniq⟩ := (hDC_part (G.connectedComponentMk u) ⟨u, hu_mem⟩ ⟨v, hv_mem⟩).mp huvC
      refine ⟨i, ⟨G.connectedComponentMk u, hu_mem, hv_mem, hi⟩, ?_⟩
      intro j ⟨C', hu', hv', hj⟩
      have hCC : C' = G.connectedComponentMk u := by
        have h1 : G.connectedComponentMk u = C' := hu'
        exact h1.symm
      subst hCC
      exact huniq j hj
    · rintro ⟨i, ⟨C, _, _, hadj⟩, -⟩
      exact (hDC_lf C i).2 hadj

lemma exists_two_neighbors_on_cycle_r5 {V : Type} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ y₁ ∈ c.support ∧ y₂ ∈ c.support ∧ G.Adj x y₁ ∧ G.Adj x y₂ := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hnd_tail : c.support.tail.Nodup := hc.support_nodup
  have hlen_sup : c.support.length = c.length + 1 := c.length_support
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, hlen_sup]; omega
  have hget_tail : ∀ j (hj : j < c.length),
      c.support.tail[j]'(by omega) = c.getVert (j + 1) := by
    intro j hj
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
  have hget_inj : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
      c.getVert i = c.getVert j → i = j := by
    intro i j hi1 hi2 hj1 hj2 heq
    have h1 : c.support.tail[i - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
      rw [hget_tail (i - 1) (by omega), hget_tail (j - 1) (by omega)]
      have hi' : i - 1 + 1 = i := by omega
      have hj' : j - 1 + 1 = j := by omega
      rw [hi', hj']
      exact heq
    have := (List.Nodup.getElem_inj_iff hnd_tail).mp h1
    omega
  obtain ⟨k, hk_lt, hkx⟩ := List.getElem_of_mem hx
  have hk_le : k ≤ c.length := by omega
  have hxk : c.getVert k = x := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem c hk_le]
    exact hkx
  by_cases hk0 : k = 0 ∨ k = c.length
  · have hxv : x = v₀ := by
      rcases hk0 with rfl | rfl
      · rw [SimpleGraph.Walk.getVert_zero] at hxk; exact hxk.symm
      · rw [SimpleGraph.Walk.getVert_length] at hxk; exact hxk.symm
    subst hxv
    refine ⟨c.getVert 1, c.getVert (c.length - 1), ?_,
      c.getVert_mem_support 1, c.getVert_mem_support (c.length - 1), ?_, ?_⟩
    · intro heq
      have := hget_inj 1 (c.length - 1) (by omega) (by omega) (by omega) (by omega) heq
      omega
    · simpa using c.adj_getVert_succ (by omega : 0 < c.length)
    · have hadj := c.adj_getVert_succ (by omega : c.length - 1 < c.length)
      have hlast : c.getVert (c.length - 1 + 1) = x := by
        have hlen' : c.length - 1 + 1 = c.length := by omega
        rw [hlen', SimpleGraph.Walk.getVert_length]
      rw [hlast] at hadj
      exact hadj.symm
  · push Not at hk0
    have hk1 : 1 ≤ k := by omega
    have hk2 : k < c.length := by omega
    refine ⟨c.getVert (k - 1), c.getVert (k + 1), ?_,
      c.getVert_mem_support (k - 1), c.getVert_mem_support (k + 1), ?_, ?_⟩
    · intro heq
      by_cases hkeq1 : k = 1
      · subst hkeq1
        have h0 : c.getVert 0 = c.getVert c.length := by
          rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
        rw [show 1 - 1 = 0 by omega, h0] at heq
        have := hget_inj c.length 2 (by omega) (by omega) (by omega) (by omega) heq
        omega
      · have := hget_inj (k - 1) (k + 1) (by omega) (by omega) (by omega) (by omega) heq
        omega
    · rw [← hxk]
      have hadj := c.adj_getVert_succ (by omega : k - 1 < c.length)
      have hk' : k - 1 + 1 = k := by omega
      rw [hk'] at hadj
      exact hadj.symm
    · rw [← hxk]
      exact c.adj_getVert_succ hk2

lemma isAcyclic_of_maxDegree_le_one_r5 {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 1) : G.IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨y₁, y₂, hne, -, -, hadj₁, hadj₂⟩ := exists_two_neighbors_on_cycle_r5 c hc (c.start_mem_support)
  have h1 : y₁ ∈ G.neighborFinset v := (mem_neighborFinset G v y₁).mpr hadj₁
  have h2 : y₂ ∈ G.neighborFinset v := (mem_neighborFinset G v y₂).mpr hadj₂
  have hcard : 2 ≤ (G.neighborFinset v).card := by
    calc 2 = ({y₁, y₂} : Finset V).card := by rw [Finset.card_pair hne]
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz
          · rw [hz]; exact h1
          · rw [hz]; exact h2)
  have hdeg : G.degree v ≤ 1 := le_trans (G.degree_le_maxDegree v) hΔ
  rw [G.card_neighborFinset_eq_degree] at hcard
  omega

lemma hasLFD_of_maxDegree_le_two_r5 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : G.maxDegree ≤ 2) :
    HasLinearForestDecomposition G ((G.maxDegree + 2) / 2) := by
  by_cases h1 : G.maxDegree ≤ 1
  · have hacyc : G.IsAcyclic := isAcyclic_of_maxDegree_le_one_r5 G h1
    have hlf : IsLinearForest G := ⟨hacyc, fun v => by
      rw [ncard_neighborSet_eq_degree_r5]
      have := G.degree_le_maxDegree v
      omega⟩
    have h1d : HasLinearForestDecomposition G 1 :=
      ⟨fun _ => G, fun _ => ⟨hlf, le_rfl⟩,
        fun u v => ⟨fun h => ⟨0, h, fun j _ => Subsingleton.elim j 0⟩, fun ⟨_, h, _⟩ => h⟩⟩
    exact hasLFD_mono_r5 (by omega) h1d
  · have hΔ2 : G.maxDegree = 2 := by omega
    have hk2 : (G.maxDegree + 2) / 2 = 2 := by omega
    rw [hk2]
    by_cases hacyc : G.IsAcyclic
    · have hlf : IsLinearForest G := ⟨hacyc, fun v => by
        rw [ncard_neighborSet_eq_degree_r5]
        have := G.degree_le_maxDegree v
        omega⟩
      have h1d : HasLinearForestDecomposition G 1 :=
        ⟨fun _ => G, fun _ => ⟨hlf, le_rfl⟩,
          fun u v => ⟨fun h => ⟨0, h, fun j _ => Subsingleton.elim j 0⟩, fun ⟨_, h, _⟩ => h⟩⟩
      exact hasLFD_mono_r5 (by omega) h1d
    · unfold SimpleGraph.IsAcyclic at hacyc
      push Not at hacyc
      obtain ⟨v₀, c₀, hc₀⟩ := hacyc
      have h3 : 3 ≤ c₀.length := hc₀.three_le_length
      let w₀ : Fin n := c₀.getVert 1
      have hvw : G.Adj v₀ w₀ := by
        simpa [w₀] using c₀.adj_getVert_succ (by omega : 0 < c₀.length)
      let G₁ : SimpleGraph (Fin n) := G.deleteEdges {s(v₀, w₀)}
      let G₂ : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(v₀, w₀)}
      have hG₁_le : G₁ ≤ G := SimpleGraph.deleteEdges_le _
      have hG₂_le : G₂ ≤ G := by
        intro u v huv
        rw [fromEdgeSet_adj, Set.mem_singleton_iff] at huv
        rw [Sym2.eq_iff] at huv
        rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvw
        · exact hvw.symm
      have hG₁_acyc : G₁.IsAcyclic := by
        intro u c hc
        -- Every vertex on c has 2 distinct G₁-neighbors (hence all its G-neighbors are G₁-neighbors on c)
        have hstep : ∀ x ∈ c.support, ∀ y : Fin n, G.Adj x y → y ∈ c.support ∧ G₁.Adj x y := by
          intro x hx y hxy
          obtain ⟨y₁, y₂, hne12, hy₁s, hy₂s, hadj₁, hadj₂⟩ := exists_two_neighbors_on_cycle_r5 c hc hx
          have hsub2 : ({y₁, y₂} : Finset (Fin n)) ⊆ G.neighborFinset x := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz
            · rw [hz]; exact (mem_neighborFinset G x y₁).mpr (hG₁_le hadj₁)
            · rw [hz]; exact (mem_neighborFinset G x y₂).mpr (hG₁_le hadj₂)
          have hcard_eq : ({y₁, y₂} : Finset (Fin n)).card = (G.neighborFinset x).card := by
            have hle := Finset.card_le_card hsub2
            rw [Finset.card_pair hne12, G.card_neighborFinset_eq_degree] at hle ⊢
            have hdx := G.degree_le_maxDegree x
            omega
          have hset_eq : ({y₁, y₂} : Finset (Fin n)) = G.neighborFinset x :=
            Finset.eq_of_subset_of_card_le hsub2 (by omega)
          have hy_mem : y ∈ ({y₁, y₂} : Finset (Fin n)) := by
            rw [hset_eq]
            exact (mem_neighborFinset G x y).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
          rcases hy_mem with hy | hy
          · rw [hy]; exact ⟨hy₁s, hadj₁⟩
          · rw [hy]; exact ⟨hy₂s, hadj₂⟩
        -- By connectedness, v₀ ∈ c.support, so G₁.Adj v₀ w₀, contradiction!
        have hv₀_mem : v₀ ∈ c.support := by
          obtain ⟨p⟩ := hconn u v₀
          have hreach : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ c.support → b ∈ c.support := by
            intro a b q
            induction q with
            | nil => exact id
            | cons hab _ ih => intro ha; exact ih (hstep _ ha _ hab).1
          exact hreach p c.start_mem_support
        have hG₁_vw : G₁.Adj v₀ w₀ := (hstep v₀ hv₀_mem w₀ hvw).2
        rw [SimpleGraph.deleteEdges_adj] at hG₁_vw
        exact hG₁_vw.2 (Set.mem_singleton _)
      have hG₁_lf : IsLinearForest G₁ := ⟨hG₁_acyc, fun v => by
        calc (G₁.neighborSet v).ncard
            ≤ (G.neighborSet v).ncard :=
              Set.ncard_le_ncard (fun w hw => hG₁_le hw) (Set.toFinite _)
          _ = G.degree v := ncard_neighborSet_eq_degree_r5 G v
          _ ≤ 2 := le_trans (G.degree_le_maxDegree v) hΔ⟩
      have hG₂_lf : IsLinearForest G₂ := by
        have hdeg1 : ∀ v : Fin n, (G₂.neighborSet v).ncard ≤ 1 := by
          intro v
          by_cases hne : G₂.neighborSet v = ∅
          · rw [hne]; simp
          · obtain ⟨w₁, hw₁⟩ := Set.nonempty_iff_ne_empty.mpr hne
            have hsing : G₂.neighborSet v ⊆ {w₁} := by
              intro w hw
              rw [mem_neighborSet, fromEdgeSet_adj, Set.mem_singleton_iff] at hw hw₁
              have heq := hw.1.trans hw₁.1.symm
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hww⟩ | ⟨_, hwv⟩
              · exact Set.mem_singleton_iff.mpr hww
              · exact absurd hwv.symm hw.2
            calc (G₂.neighborSet v).ncard
                ≤ ({w₁} : Set (Fin n)).ncard := Set.ncard_le_ncard hsing (Set.finite_singleton w₁)
              _ = 1 := Set.ncard_singleton w₁
        refine ⟨?_, fun v => le_trans (hdeg1 v) (by omega)⟩
        classical
        have hG₂_max : G₂.maxDegree ≤ 1 := G₂.maxDegree_le_of_forall_degree_le 1 (fun v => by
          rw [← ncard_neighborSet_eq_degree_r5]
          exact hdeg1 v)
        exact isAcyclic_of_maxDegree_le_one_r5 G₂ hG₂_max
      refine ⟨fun i => if i = 0 then G₁ else G₂, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact ⟨hG₁_lf, hG₁_le⟩
        · exact ⟨hG₂_lf, hG₂_le⟩
      · intro u v
        constructor
        · intro huv
          by_cases he : s(u, v) = s(v₀, w₀)
          · refine ⟨1, ?_, ?_⟩
            · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
              exact ⟨Set.mem_singleton_iff.mpr he, G.ne_of_adj huv⟩
            · intro j hj
              fin_cases j
              · change G₁.Adj u v at hj
                rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hj
                exact absurd he hj.2
              · rfl
          · refine ⟨0, ?_, ?_⟩
            · simp only [Fin.isValue, ↓reduceIte, G₁, SimpleGraph.deleteEdges_adj,
                Set.mem_singleton_iff]
              exact ⟨huv, he⟩
            · intro j hj
              fin_cases j
              · rfl
              · change G₂.Adj u v at hj
                rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hj
                exact absurd hj.1 he
        · rintro ⟨i, hi, -⟩
          fin_cases i
          · exact hG₁_le hi
          · exact hG₂_le hi

lemma hasLFD_of_isAcyclic_aux_r5 {n : ℕ} (Δ : ℕ) :
    ∀ m : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.IsAcyclic → G.maxDegree ≤ Δ →
        HasLinearForestDecomposition G ((Δ + 2) / 2) := by
  intro m
  induction m with
  | zero =>
    intro G _ hcard _ _
    have hbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      have hmem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
      omega
    subst hbot
    exact ⟨fun _ => ⊥, fun _ => ⟨isLinearForest_bot, le_rfl⟩,
      fun u v => iff_of_false (fun h => h) fun ⟨_, h, _⟩ => h⟩
  | succ m ih =>
    intro G _ hcard hacyc hΔ
    -- Pick an edge of G to find a nontrivial connected component (hence a tree with a leaf)
    have hne_e : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨ed, hed⟩ := hne_e
    have hex_edge : ∃ a b : Fin n, G.Adj a b := by
      induction ed using Sym2.ind with
      | _ a b => exact ⟨a, b, mem_edgeFinset.mp hed⟩
    obtain ⟨a, b, hab⟩ := hex_edge
    let C := G.connectedComponentMk a
    have htree : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
    have hbC : b ∈ C.supp := ConnectedComponent.eq.mpr hab.symm.reachable
    have hne_ab : (⟨a, rfl⟩ : C.supp) ≠ ⟨b, hbC⟩ := fun h => G.ne_of_adj hab (congrArg Subtype.val h)
    have : Nontrivial C.supp := ⟨⟨⟨a, rfl⟩, ⟨b, hbC⟩, hne_ab⟩⟩
    classical
    obtain ⟨vC, hvC_deg⟩ := htree.exists_vert_degree_one_of_nontrivial
    let v : Fin n := vC.1
    -- G.degree v = C.toSimpleGraph.degree vC = 1
    have hv_deg : G.degree v = 1 := by
      rw [← hvC_deg, ← G.card_neighborFinset_eq_degree, ← C.toSimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
      · have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw
        have hv_eq : G.connectedComponentMk v = C := vC.2
        change G.connectedComponentMk w = C
        rw [← hv_eq]
        exact ConnectedComponent.eq.mpr hvw.symm.reachable
      · intro w hw
        exact (mem_neighborFinset C.toSimpleGraph vC _).mpr ((mem_neighborFinset G v w).mp hw)
      · intro w₁ _ w₂ _ h
        exact congrArg Subtype.val h
      · intro wC hwC
        refine ⟨wC.1, (mem_neighborFinset G v wC.1).mpr ((mem_neighborFinset C.toSimpleGraph vC wC).mp hwC), rfl⟩
    -- Obtain the unique neighbor u of v
    obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hv_deg]; omega : 0 < (G.neighborFinset v).card)
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu_mem
    have hvu_uniq : ∀ w : Fin n, G.Adj v w → w = u := by
      intro w hvw
      have hcard1 : (G.neighborFinset v).card = 1 := by
        rw [G.card_neighborFinset_eq_degree, hv_deg]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      have hwz : w = z := Finset.mem_singleton.mp (hz ▸ (mem_neighborFinset G v w).mpr hvw)
      have huz : u = z := Finset.mem_singleton.mp (hz ▸ hu_mem)
      exact hwz.trans huz.symm
    -- Delete leaf edge s(v, u)
    let G' : SimpleGraph (Fin n) := G.deleteEdges {s(v, u)}
    have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
    have hG'_acyc : G'.IsAcyclic := hacyc.anti hG'_le
    have hG'_Δ : G'.maxDegree ≤ Δ := by
      apply G'.maxDegree_le_of_forall_degree_le
      intro x
      have hx_le : G'.degree x ≤ G.degree x := SimpleGraph.degree_le_of_le hG'_le
      exact le_trans hx_le (le_trans (G.degree_le_maxDegree x) hΔ)
    have hG'_card : G'.edgeFinset.card = m := by
      have hmem : s(v, u) ∈ G.edgeFinset := mem_edgeFinset.mpr hvu
      have heq : G'.edgeFinset = G.edgeFinset.erase s(v, u) := by
        ext e
        simp only [mem_edgeFinset, Finset.mem_erase, G', SimpleGraph.edgeSet_deleteEdges,
          Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      rw [heq, Finset.card_erase_of_mem hmem, hcard]
      omega
    obtain ⟨D, hD, hpart⟩ := ih G' hG'_card hG'_acyc hG'_Δ
    -- Find a color i₀ with (D i₀).degree u ≤ 1
    have hu_deg' : G'.degree u ≤ Δ - 1 := by
      have hsub : G'.neighborFinset u ⊆ (G.neighborFinset u).erase v := by
        intro w hw
        have h' := (mem_neighborFinset G' u w).mp hw
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at h'
        refine Finset.mem_erase.mpr ⟨?_, (mem_neighborFinset G u w).mpr h'.1⟩
        intro hEq; subst hEq
        exact h'.2 (Sym2.eq_swap)
      have hv_in : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hvu.symm
      have hlt : G'.degree u ≤ G.degree u - 1 := by
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        calc (G'.neighborFinset u).card
            ≤ ((G.neighborFinset u).erase v).card := Finset.card_le_card hsub
          _ = (G.neighborFinset u).card - 1 := Finset.card_erase_of_mem hv_in
      have huΔ : G.degree u ≤ Δ := le_trans (G.degree_le_maxDegree u) hΔ
      omega
    have hsum_deg : ∑ i : Fin ((Δ + 2) / 2), (D i).degree u = G'.degree u := by
      have hbi : (G'.neighborFinset u).card =
          (Finset.univ.biUnion fun i : Fin ((Δ + 2) / 2) => (D i).neighborFinset u).card := by
        congr 1
        ext w
        simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        rw [hpart u w]
        exact ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ =>
          (hpart u w).mp ((hD i).2 hi)⟩
      rw [← G'.card_neighborFinset_eq_degree, hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact (D i).card_neighborFinset_eq_degree u
      · intro i _ j _ hij
        change Disjoint ((D i).neighborFinset u) ((D j).neighborFinset u)
        rw [Finset.disjoint_left]
        intro w hwi hwj
        have hi := (mem_neighborFinset (D i) u w).mp hwi
        have hj := (mem_neighborFinset (D j) u w).mp hwj
        obtain ⟨k, _, huniq⟩ := (hpart u w).mp ((hD i).2 hi)
        exact hij ((huniq i hi).trans (huniq j hj).symm)
    have hex_i₀ : ∃ i₀ : Fin ((Δ + 2) / 2), (D i₀).degree u ≤ 1 := by
      by_contra hall
      push Not at hall
      have hge : 2 * ((Δ + 2) / 2) ≤ ∑ i : Fin ((Δ + 2) / 2), (D i).degree u := by
        calc 2 * ((Δ + 2) / 2)
            = ∑ _i : Fin ((Δ + 2) / 2), 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ i : Fin ((Δ + 2) / 2), (D i).degree u := Finset.sum_le_sum fun i _ => hall i
      have hposΔ : 1 ≤ Δ := by
        have := G.degree_le_maxDegree v
        omega
      omega
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    -- Add edge s(v, u) to D i₀
    let E₀ : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(v, u)}
    let D' : Fin ((Δ + 2) / 2) → SimpleGraph (Fin n) := fun i =>
      if i = i₀ then D i₀ ⊔ E₀ else D i
    have hE₀_le : E₀ ≤ G := by
      intro x y hxy
      rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvu
      · exact hvu.symm
    have hD'_le : ∀ i, D' i ≤ G := by
      intro i
      dsimp only [D']
      split_ifs
      · exact sup_le (le_trans (hD i₀).2 hG'_le) hE₀_le
      · exact le_trans (hD i).2 hG'_le
    refine ⟨D', ?_, ?_⟩
    · intro i
      refine ⟨⟨hacyc.anti (hD'_le i), ?_⟩, hD'_le i⟩
      intro x
      dsimp only [D']
      split_ifs with hi
      · rw [ncard_neighborSet_eq_degree_r5]
        by_cases hxv : x = v
        · subst hxv
          have hle1 : (D i₀ ⊔ E₀).degree v ≤ G.degree v :=
            SimpleGraph.degree_le_of_le (sup_le (le_trans (hD i₀).2 hG'_le) hE₀_le)
          omega
        · by_cases hxu : x = u
          · rw [hxu]
            have hsub : (D i₀ ⊔ E₀).neighborFinset u ⊆ insert v ((D i₀).neighborFinset u) := by
              intro w hw
              rw [mem_neighborFinset, SimpleGraph.sup_adj] at hw
              rcases hw with h1 | h2
              · exact Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr h1)
              · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
                rcases h2.1 with ⟨huv', _⟩ | ⟨_, rfl⟩
                · exact absurd huv'.symm (G.ne_of_adj hvu)
                · exact Finset.mem_insert_self v _
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            calc ((D i₀ ⊔ E₀).neighborFinset u).card
                ≤ (insert v ((D i₀).neighborFinset u)).card := Finset.card_le_card hsub
              _ ≤ ((D i₀).neighborFinset u).card + 1 := Finset.card_insert_le _ _
              _ = (D i₀).degree u + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
              _ ≤ 2 := by omega
          · have heq : (D i₀ ⊔ E₀).neighborFinset x = (D i₀).neighborFinset x := by
              ext w
              simp only [mem_neighborFinset, SimpleGraph.sup_adj, or_iff_left_iff_imp]
              intro h2
              rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
              rcases h2.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hxv
              · exact absurd rfl hxu
            rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
              SimpleGraph.card_neighborFinset_eq_degree, ← ncard_neighborSet_eq_degree_r5]
            exact (hD i₀).1.2 x
      · exact (hD i).1.2 x
    · intro x y
      constructor
      · intro hxy
        by_cases he : s(x, y) = s(v, u)
        · refine ⟨i₀, ?_, ?_⟩
          · simp only [D', ↓reduceIte, SimpleGraph.sup_adj]
            exact Or.inr ⟨Set.mem_singleton_iff.mpr he, G.ne_of_adj hxy⟩
          · intro j hj
            by_contra hne
            simp only [D', hne, ↓reduceIte] at hj
            have hG'xy : G'.Adj x y := (hD j).2 hj
            rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hG'xy
            exact hG'xy.2 he
        · have hG'xy : G'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr he⟩
          obtain ⟨j, hj, huniq⟩ := (hpart x y).mp hG'xy
          refine ⟨j, ?_, ?_⟩
          · dsimp only [D']
            split_ifs with hj0
            · exact Or.inl (hj0 ▸ hj)
            · exact hj
          · intro l hl
            dsimp only [D'] at hl
            split_ifs at hl with hli
            · rcases hl with h1 | h2
              · subst hli; exact huniq l h1
              · rw [fromEdgeSet_adj, Set.mem_singleton_iff] at h2
                exact absurd h2.1 he
            · exact huniq l hl
      · rintro ⟨i, hi, -⟩
        exact hD'_le i hi

theorem main : H1 → H2 → H3 →
    type_of% @LinearArboricityConjecture.linear_arboricity_conjecture := by
  intro h1 h2 h3 V _ G _
  classical
  -- Step 1: Reduce to concrete Fin n
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let Gf : SimpleGraph (Fin n) := G.comap e.symm
  have he_iso : G ≃g Gf :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [Gf] }
  have hmax_eq : Gf.maxDegree = G.maxDegree := maxDegree_iso_r5 G Gf he_iso
  suffices hGf : HasLinearForestDecomposition Gf ((Gf.maxDegree + 2) / 2) by
    rw [← hmax_eq]
    exact Nat.sInf_le (hasLFD_of_iso_r5 G Gf he_iso hGf)
  -- Step 2: Connected-component reduction
  apply hasLFD_of_connectedComponents_r5 Gf
  intro C
  let m := Fintype.card C.supp
  let eC : C.supp ≃ Fin m := Fintype.equivFin C.supp
  let GC : SimpleGraph (Fin m) := (Gf.induce C.supp).comap eC.symm
  have heC_iso : Gf.induce C.supp ≃g GC :=
    { toEquiv := eC
      map_rel_iff' := by
        intro a b
        simp [GC] }
  have hGC_max_le : GC.maxDegree ≤ Gf.maxDegree := by
    rw [maxDegree_iso_r5 (Gf.induce C.supp) GC heC_iso]
    apply (Gf.induce C.supp).maxDegree_le_of_forall_degree_le
    intro v
    have hdeg_le : (Gf.induce C.supp).degree v ≤ Gf.degree v.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro w hw
        exact (mem_neighborFinset Gf v.1 w.1).mpr ((mem_neighborFinset _ v w).mp hw)
      · intro w₁ _ w₂ _ h
        exact Subtype.ext h
    exact le_trans hdeg_le (Gf.degree_le_maxDegree v.1)
  have hGC_conn : GC.Connected := by
    have hC_conn : (Gf.induce C.supp).Connected := C.connected_toSimpleGraph
    exact {
      preconnected := fun a b => by
        obtain ⟨p⟩ := hC_conn.preconnected (heC_iso.symm a) (heC_iso.symm b)
        exact ⟨(p.map heC_iso.toHom).copy (heC_iso.apply_symm_apply a) (heC_iso.apply_symm_apply b)⟩
      nonempty := ⟨eC ⟨C.nonempty_supp.some, C.nonempty_supp.some_mem⟩⟩ }
  suffices hGC : HasLinearForestDecomposition GC ((GC.maxDegree + 2) / 2) by
    exact hasLFD_mono_r5 (by omega) (hasLFD_of_iso_r5 (Gf.induce C.supp) GC heC_iso hGC)
  -- Step 3: Unconditional closure of maxDegree ≤ 2
  by_cases hΔ2 : GC.maxDegree ≤ 2
  · exact hasLFD_of_maxDegree_le_two_r5 GC hGC_conn hΔ2
  have hΔ3 : 3 ≤ GC.maxDegree := by omega
  -- Step 4: Unconditional closure of forests (Akiyama-Exoo-Harary 1980)
  by_cases hacyc : GC.IsAcyclic
  · exact hasLFD_of_isAcyclic_aux_r5 GC.maxDegree GC.edgeFinset.card GC rfl hacyc le_rfl
  -- Step 5: Dispatch to H1 (complete), H2 (complete bipartite), H3 (open core)
  by_cases hcomp : ∀ u v : Fin m, u ≠ v → GC.Adj u v
  · have hm4 : 4 ≤ m := by
      have hm_pos : 0 < m := by
        obtain ⟨v⟩ := hGC_conn.nonempty
        exact Fin.pos v
      have hdeg_le : ∀ v : Fin m, GC.degree v ≤ m - 1 := by
        intro v
        have hsub : GC.neighborFinset v ⊆ Finset.univ.erase v := by
          intro w hw
          exact Finset.mem_erase.mpr ⟨(GC.ne_of_adj ((mem_neighborFinset GC v w).mp hw)).symm, Finset.mem_univ w⟩
        rw [← GC.card_neighborFinset_eq_degree]
        calc (GC.neighborFinset v).card
            ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
          _ = m - 1 := by simp
      have hmax_le : GC.maxDegree ≤ m - 1 :=
        GC.maxDegree_le_of_forall_degree_le (m - 1) hdeg_le
      omega
    exact hasLFD_of_le_linearArboricity_r5 GC (h1 m GC hm4 hcomp)
  · by_cases hbip : ∃ S : Finset (Fin m), ∀ u v : Fin m, GC.Adj u v ↔ (u ∈ S ↔ v ∉ S)
    · exact hasLFD_of_le_linearArboricity_r5 GC (h2 m GC hGC_conn hΔ3 hbip)
    · exact hasLFD_of_le_linearArboricity_r5 GC (h3 m GC hGC_conn hacyc hΔ3 hcomp hbip)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5
