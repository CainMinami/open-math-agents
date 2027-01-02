import FormalConjectures.Wikipedia.VizingConjecture
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-
Vizing's conjecture: connected-component canonicalization, Barcalkin-German
spanning-supergraph elimination, and split into domination number 2, trees,
and the open non-tree non-Barcalkin-German core.

Unconditionally proved inside this reduction:
1. Isomorphism invariance, edge-addition monotonicity, and box-product commutativity
   of `SimpleGraph.dominationNumber`.
2. Connected-component decomposition and `Fin m`/`Fin n` canonicalization for both
   factors of `G □ H`.
3. Unconditional discharge of factors with domination number at most `1`.
4. The Barcalkin-German (1979) spanning-supergraph theorem: if `G ≤ G'` with
   `γ(G') = γ(G)` and `V(G')` partitions into `γ(G')` cliques of `G'`, then
   `γ(G) * γ(H) ≤ γ(G □ H)` for every finite simple graph `H`.
5. Symmetry reduction `γ(G) ≤ γ(H)` for the open core.

Hypotheses:
* `H1`: Connected `G` on `Fin m` with `γ(G) = 2` and connected `H` on `Fin n` with
  `2 ≤ γ(H)` (Barcalkin-German 1979, proved immediately in `R5.H1`).
* `H2`: Connected tree `G` on `Fin m` with `3 ≤ γ(G)` and connected `H` on `Fin n`
  with `3 ≤ γ(H)` (Jacobson-Kinch 1986 / Fink-Jacobson-Kinch-Roberts 1985,
  proved immediately in `R5.H2` via Meir-Moon 1975).
* `H3`: The open core: connected non-tree `G` on `Fin m` and connected non-tree `H`
  on `Fin n` with `3 ≤ γ(G) ≤ γ(H)` such that neither factor belongs to the
  Barcalkin-German spanning-supergraph class.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R5

open SimpleGraph Finset

lemma dominationNumber_anti {α : Type} [Fintype α] [DecidableEq α]
    {G G' : SimpleGraph α} (hle : G ≤ G') :
    G'.dominationNumber ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isNDominatingSet_dominationNumber
  have hD' : G'.IsDominating (D : Set α) := by
    intro v
    rcases hD v with hv | ⟨w, hw, hadj⟩
    · exact Or.inl hv
    · exact Or.inr ⟨w, hw, hle hadj⟩
  exact (G'.dominationNumber_le_of_isDominating D hD').trans hcard.le

lemma boxProd_mono {α β : Type} {G G' : SimpleGraph α} {H H' : SimpleGraph β}
    (hG : G ≤ G') (hH : H ≤ H') :
    (G □ H) ≤ (G' □ H') := by
  intro p q hpq
  rw [boxProd_adj] at hpq ⊢
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hG h1, h2⟩
  · exact Or.inr ⟨hH h1, h2⟩

lemma dominationNumber_le_of_iso {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    H.dominationNumber ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isNDominatingSet_dominationNumber
  have hD' : H.IsDominating ((D.image e : Finset β) : Set β) := by
    intro v
    rcases hD (e.symm v) with hv | ⟨w, hw, hadj⟩
    · refine Or.inl (Finset.mem_coe.mpr ?_)
      rw [Finset.mem_image]
      exact ⟨e.symm v, Finset.mem_coe.mp hv, e.apply_symm_apply v⟩
    · refine Or.inr ⟨e w, Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_coe.mp hw)), ?_⟩
      have h' : H.Adj (e (e.symm v)) (e w) := e.map_adj_iff.mpr hadj
      simpa using h'
  exact (H.dominationNumber_le_of_isDominating (D.image e) hD').trans
    (Finset.card_image_le.trans hcard.le)

lemma dominationNumber_iso {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    G.dominationNumber = H.dominationNumber :=
  le_antisymm (dominationNumber_le_of_iso e.symm) (dominationNumber_le_of_iso e)

lemma dominationNumber_boxProd_comm_le {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    (H □ G).dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  refine (dominationNumber_le_of_isDominating _ (D.image Prod.swap) fun v => ?_).trans
    (hc ▸ Finset.card_image_le)
  rcases hD v.swap with h | ⟨w, hw, hadj⟩
  · exact Or.inl (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨_, Finset.mem_coe.mp h, Prod.swap_swap v⟩))
  · refine Or.inr ⟨w.swap, Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw)), ?_⟩
    simpa [boxProd_adj, or_comm, and_comm] using hadj

lemma dominationNumber_boxProd_comm {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    (G □ H).dominationNumber = (H □ G).dominationNumber :=
  le_antisymm (dominationNumber_boxProd_comm_le H G) (dominationNumber_boxProd_comm_le G H)

lemma dominationNumber_eq_zero_of_isEmpty {α : Type} [Fintype α] [DecidableEq α]
    [IsEmpty α] (G : SimpleGraph α) :
    G.dominationNumber = 0 :=
  Nat.le_zero.mp (G.dominationNumber_le_of_isDominating ∅ (fun v => (IsEmpty.false v).elim))

lemma vizing_of_dominationNumber_le_one {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hG : G.dominationNumber ≤ 1) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  by_cases h0 : G.dominationNumber = 0
  · simp [h0]
  · have h1 : G.dominationNumber = 1 := by omega
    have hne : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := dominationNumber_eq_zero_of_isEmpty G
      omega
    rw [h1, one_mul, dominationNumber_boxProd_comm]
    exact dominationNumber_le_dominationNumber_boxProd H G

/-- Barcalkin-German (1979): if the vertices of `G` partition into `γ(G)` cliques, then
`γ(G) * γ(H) ≤ γ(G □ H)` for every finite simple graph `H`. -/
lemma barcalkin_german_clique {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (c : α → Fin G.dominationNumber)
    (hclique : ∀ x y, x ≠ y → c x = c y → G.Adj x y) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  let k := G.dominationNumber
  obtain ⟨D, hD, hDcard⟩ := (G □ H).exists_isNDominatingSet_dominationNumber
  let P : Fin k → Finset β := fun i => (D.filter fun p => c p.1 = i).image Prod.snd
  let U : Fin k → Finset β := fun i =>
    Finset.univ.filter fun y => y ∉ P i ∧ ∀ z ∈ P i, ¬ H.Adj y z
  have hPU_dom : ∀ i : Fin k, H.dominationNumber ≤ (P i).card + (U i).card := by
    intro i
    have hdom : H.IsDominating ((P i ∪ U i : Finset β) : Set β) := by
      intro y
      by_cases hyP : y ∈ P i
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hyP))
      · by_cases hadj : ∃ z ∈ P i, H.Adj y z
        · obtain ⟨z, hzP, hyz⟩ := hadj
          exact Or.inr ⟨z, Finset.mem_coe.mpr (Finset.mem_union_left _ hzP), hyz⟩
        · push Not at hadj
          exact Or.inl (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyP, hadj⟩)))
    exact (H.dominationNumber_le_of_isDominating (P i ∪ U i) hdom).trans
      (Finset.card_union_le (P i) (U i))
  have hfibre : ∀ y : β,
      (Finset.univ.filter fun i : Fin k => y ∈ P i).card +
      (Finset.univ.filter fun i : Fin k => y ∈ U i).card ≤
      (D.filter fun p => p.2 = y).card := by
    intro y
    set Ay : Finset (Fin k) := Finset.univ.filter fun i => y ∈ P i
    set By : Finset (Fin k) := Finset.univ.filter fun i => y ∈ U i
    set My : Finset (Fin k) := Finset.univ \ (Ay ∪ By)
    set Sy : Finset α := (D.filter fun p => p.2 = y).image Prod.fst
    have hSy_card : Sy.card = (D.filter fun p => p.2 = y).card := by
      refine Finset.card_image_of_injOn ?_
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext hpq (hp.2.trans hq.2.symm)
    have hAB_disj : Disjoint Ay By := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hiB).2).2.1 (Finset.mem_filter.mp hiA).2
    have hsum_k : Ay.card + By.card + My.card = k := by
      have h1 : (Ay ∪ By).card + My.card = (Finset.univ : Finset (Fin k)).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [Finset.card_union_of_disjoint hAB_disj, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    let MyNE : Finset (Fin k) := My.filter fun i => ∃ x : α, c x = i
    let Ty : Finset α := MyNE.attach.image fun i =>
      Classical.choose (Finset.mem_filter.mp (show i.1 ∈ My.filter _ from i.2)).2
    have hTy_card : Ty.card ≤ My.card := by
      calc Ty.card ≤ MyNE.attach.card := Finset.card_image_le
        _ = MyNE.card := Finset.card_attach
        _ ≤ My.card := Finset.card_filter_le _ _
    have hdomG : G.IsDominating ((Sy ∪ Ty : Finset α) : Set α) := by
      intro x
      set i := c x
      by_cases hiA : i ∈ Ay
      · have hyP : y ∈ P i := (Finset.mem_filter.mp hiA).2
        rw [Finset.mem_image] at hyP
        obtain ⟨⟨w, y'⟩, hwD, hy'⟩ := hyP
        simp only [Finset.mem_filter] at hwD
        dsimp only at hy'
        rw [hy'] at hwD
        have hwSy : w ∈ Sy :=
          Finset.mem_image.mpr ⟨(w, y), Finset.mem_filter.mpr ⟨hwD.1, rfl⟩, rfl⟩
        by_cases hxw : x = w
        · subst hxw
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hwSy))
        · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ hwSy),
            hclique x w hxw hwD.2.symm⟩
      · by_cases hiB : i ∈ By
        · have hyU : y ∈ U i := (Finset.mem_filter.mp hiB).2
          have hyU' := (Finset.mem_filter.mp hyU).2
          rcases hD (x, y) with hxy | ⟨⟨w, z⟩, hwzD, hadj⟩
          · have hxSy : x ∈ Sy :=
              Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxy, rfl⟩, rfl⟩
            exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hxSy))
          · rw [boxProd_adj] at hadj
            rcases hadj with ⟨hxw, hyz⟩ | ⟨hyz, hxw⟩
            · dsimp only at hyz
              rw [← hyz] at hwzD
              have hwSy : w ∈ Sy := Finset.mem_image.mpr
                ⟨(w, y), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hwzD, rfl⟩, rfl⟩
              exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ hwSy), hxw⟩
            · dsimp only at hxw hyz
              rw [← hxw] at hwzD
              have hzP : z ∈ P i := Finset.mem_image.mpr
                ⟨(x, z), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hwzD, rfl⟩, rfl⟩
              exact (hyU'.2 z hzP hyz).elim
        · have hiM : i ∈ My :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => by
              rcases Finset.mem_union.mp h with h1 | h2
              · exact hiA h1
              · exact hiB h2⟩
          have hiNE : i ∈ MyNE := Finset.mem_filter.mpr ⟨hiM, ⟨x, rfl⟩⟩
          let w : α := Classical.choose (Finset.mem_filter.mp (show i ∈ My.filter _ from hiNE)).2
          have hcw : c w = i :=
            Classical.choose_spec (Finset.mem_filter.mp (show i ∈ My.filter _ from hiNE)).2
          have hwTy : w ∈ Ty :=
            Finset.mem_image.mpr ⟨⟨i, hiNE⟩, Finset.mem_attach _ _, rfl⟩
          by_cases hxw : x = w
          · rw [hxw]
            exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ hwTy))
          · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ hwTy),
              hclique x w hxw hcw.symm⟩
    have hk_le : k ≤ Sy.card + My.card :=
      (G.dominationNumber_le_of_isDominating (Sy ∪ Ty) hdomG).trans
        ((Finset.card_union_le Sy Ty).trans (Nat.add_le_add_left hTy_card _))
    omega
  have hsum_P : (∑ i : Fin k, (P i).card) =
      ∑ y : β, (Finset.univ.filter fun i : Fin k => y ∈ P i).card := by
    trans ∑ i : Fin k, ∑ y : β, if y ∈ P i then 1 else 0
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext y
      simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
  have hsum_U : (∑ i : Fin k, (U i).card) =
      ∑ y : β, (Finset.univ.filter fun i : Fin k => y ∈ U i).card := by
    trans ∑ i : Fin k, ∑ y : β, if y ∈ U i then 1 else 0
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext y
      simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
  have hsum_D : (∑ y : β, (D.filter fun p => p.2 = y).card) = D.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro y1 _ y2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  calc k * H.dominationNumber
      = ∑ _i : Fin k, H.dominationNumber := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i : Fin k, ((P i).card + (U i).card) := Finset.sum_le_sum fun i _ => hPU_dom i
    _ = (∑ i : Fin k, (P i).card) + (∑ i : Fin k, (U i).card) := Finset.sum_add_distrib
    _ = (∑ y : β, (Finset.univ.filter fun i : Fin k => y ∈ P i).card) +
        (∑ y : β, (Finset.univ.filter fun i : Fin k => y ∈ U i).card) := by
        rw [hsum_P, hsum_U]
    _ = ∑ y : β, ((Finset.univ.filter fun i : Fin k => y ∈ P i).card +
        (Finset.univ.filter fun i : Fin k => y ∈ U i).card) := Finset.sum_add_distrib.symm
    _ ≤ ∑ y : β, (D.filter fun p => p.2 = y).card := Finset.sum_le_sum fun y _ => hfibre y
    _ = D.card := hsum_D
    _ = (G □ H).dominationNumber := hDcard

/-- Barcalkin-German (1979) spanning-supergraph theorem: if `G` is a spanning subgraph of
`G'` with `γ(G') = γ(G)` and `G'` partitions into `γ(G')` cliques, then
`γ(G) * γ(H) ≤ γ(G □ H)` for every finite simple graph `H`. -/
lemma barcalkin_german_supergraph {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G G' : SimpleGraph α) (H : SimpleGraph β)
    (hle : G ≤ G') (hγ : G'.dominationNumber = G.dominationNumber)
    (c : α → Fin G'.dominationNumber)
    (hclique : ∀ x y, x ≠ y → c x = c y → G'.Adj x y) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  calc G.dominationNumber * H.dominationNumber
      = G'.dominationNumber * H.dominationNumber := by rw [hγ]
    _ ≤ (G' □ H).dominationNumber := barcalkin_german_clique G' H c hclique
    _ ≤ (G □ H).dominationNumber := dominationNumber_anti (boxProd_mono hle le_rfl)

lemma vizing_of_connected_fin_left {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (hstep : ∀ (m : ℕ) (Gc : SimpleGraph (Fin m)), Gc.Connected →
      Gc.dominationNumber * H.dominationNumber ≤ (Gc □ H).dominationNumber) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨D, hD, hDcard⟩ := (G □ H).exists_isNDominatingSet_dominationNumber
  have hcard_C : ∀ C : G.ConnectedComponent,
      ∃ (m : ℕ) (e : C.supp ≃ Fin m), True := fun C => by
    let _ : Fintype C.supp := Fintype.ofFinite _
    exact ⟨Fintype.card C.supp, Fintype.equivFin C.supp, trivial⟩
  let mC : G.ConnectedComponent → ℕ := fun C => (hcard_C C).choose
  let eC : ∀ C : G.ConnectedComponent, C.supp ≃ Fin (mC C) :=
    fun C => (hcard_C C).choose_spec.choose
  let GC : ∀ C : G.ConnectedComponent, SimpleGraph (Fin (mC C)) :=
    fun C => G.comap (fun i => ((eC C).symm i).1)
  have hGC_conn : ∀ C : G.ConnectedComponent, (GC C).Connected := by
    intro C
    let iso : C.toSimpleGraph ≃g GC C :=
      { toEquiv := eC C
        map_rel_iff' := by
          intro a b
          change G.Adj (((eC C).symm (eC C a)).1) (((eC C).symm (eC C b)).1) ↔ G.Adj a.1 b.1
          simp }
    exact iso.connected_iff.mp C.connected_toSimpleGraph
  have hG_le : G.dominationNumber ≤ ∑ C : G.ConnectedComponent, (GC C).dominationNumber := by
    have hS : ∀ C : G.ConnectedComponent,
        ∃ S : Finset (Fin (mC C)), (GC C).IsNDominatingSet (GC C).dominationNumber S :=
      fun C => (GC C).exists_isNDominatingSet_dominationNumber
    let SC : ∀ C : G.ConnectedComponent, Finset (Fin (mC C)) := fun C => (hS C).choose
    let S : Finset α :=
      Finset.univ.biUnion fun C => (SC C).image fun i => ((eC C).symm i).1
    have hSdom : G.IsDominating (S : Set α) := by
      intro v
      set C := G.connectedComponentMk v
      have hvC : v ∈ C.supp := rfl
      have hSC := (hS C).choose_spec.isDominating (eC C ⟨v, hvC⟩)
      rcases hSC with hi | ⟨j, hj, hadj⟩
      · refine Or.inl (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, ?_⟩))
        rw [Finset.mem_image]
        exact ⟨eC C ⟨v, hvC⟩, Finset.mem_coe.mp hi, by simp⟩
      · refine Or.inr ⟨((eC C).symm j).1, Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C,
            Finset.mem_image_of_mem _ (Finset.mem_coe.mp hj)⟩), ?_⟩
        change G.Adj (((eC C).symm (eC C ⟨v, hvC⟩)).1) (((eC C).symm j).1) at hadj
        simpa using hadj
    calc G.dominationNumber ≤ S.card := G.dominationNumber_le_of_isDominating S hSdom
      _ ≤ ∑ C : G.ConnectedComponent, ((SC C).image fun i => ((eC C).symm i).1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ C : G.ConnectedComponent, (SC C).card :=
          Finset.sum_le_sum fun C _ => Finset.card_image_le
      _ = ∑ C : G.ConnectedComponent, (GC C).dominationNumber :=
          Finset.sum_congr rfl fun C _ => (hS C).choose_spec.card_eq
  have hDC_le : ∀ C : G.ConnectedComponent,
      (GC C □ H).dominationNumber ≤ (D.filter fun p => G.connectedComponentMk p.1 = C).card := by
    intro C
    set DC := D.filter fun p => G.connectedComponentMk p.1 = C
    let D' : Finset (Fin (mC C) × β) := DC.attach.image fun p =>
      (eC C ⟨p.1.1, (Finset.mem_filter.mp (show p.1 ∈ D.filter _ from p.2)).2⟩, p.1.2)
    have hD'dom : (GC C □ H).IsDominating (D' : Set (Fin (mC C) × β)) := by
      intro ⟨i, b⟩
      set x := ((eC C).symm i).1
      have hxC : G.connectedComponentMk x = C := ((eC C).symm i).2
      rcases hD (x, b) with hxb | ⟨⟨w, c⟩, hwcD, hadj⟩
      · have hxbDC : (x, b) ∈ DC := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxb, hxC⟩
        refine Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨(x, b), hxbDC⟩, Finset.mem_attach _ _,
            Prod.ext (by convert (eC C).apply_symm_apply i) rfl⟩))
      · rw [boxProd_adj] at hadj
        rcases hadj with ⟨hxw, hbc⟩ | ⟨hbc, hxw⟩
        · dsimp only at hxw hbc
          rw [← hbc] at hwcD
          have hwC : G.connectedComponentMk w = C := by
            rw [← hxC]
            exact (ConnectedComponent.eq.mpr hxw.reachable).symm
          have hwbDC : (w, b) ∈ DC := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hwcD, hwC⟩
          refine Or.inr ⟨(eC C ⟨w, hwC⟩, b), Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨(w, b), hwbDC⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
          rw [boxProd_adj]
          refine Or.inl ⟨?_, rfl⟩
          change G.Adj x (((eC C).symm (eC C ⟨w, hwC⟩)).1)
          simpa using hxw
        · dsimp only at hbc hxw
          rw [← hxw] at hwcD
          have hxcDC : (x, c) ∈ DC := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hwcD, hxC⟩
          refine Or.inr ⟨(i, c), Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨(x, c), hxcDC⟩, Finset.mem_attach _ _,
              Prod.ext (by convert (eC C).apply_symm_apply i) rfl⟩), ?_⟩
          rw [boxProd_adj]
          exact Or.inr ⟨hbc, rfl⟩
    calc (GC C □ H).dominationNumber ≤ D'.card :=
          (GC C □ H).dominationNumber_le_of_isDominating D' hD'dom
      _ ≤ DC.attach.card := Finset.card_image_le
      _ = DC.card := Finset.card_attach
  have hsum_DC : (∑ C : G.ConnectedComponent,
      (D.filter fun p => G.connectedComponentMk p.1 = C).card) = D.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro C1 _ C2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  calc G.dominationNumber * H.dominationNumber
      ≤ (∑ C : G.ConnectedComponent, (GC C).dominationNumber) * H.dominationNumber :=
        Nat.mul_le_mul_right _ hG_le
    _ = ∑ C : G.ConnectedComponent, (GC C).dominationNumber * H.dominationNumber :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ C : G.ConnectedComponent, (GC C □ H).dominationNumber :=
        Finset.sum_le_sum fun C _ => hstep (mC C) (GC C) (hGC_conn C)
    _ ≤ ∑ C : G.ConnectedComponent,
        (D.filter fun p => G.connectedComponentMk p.1 = C).card :=
        Finset.sum_le_sum fun C _ => hDC_le C
    _ = D.card := hsum_DC
    _ = (G □ H).dominationNumber := hDcard

lemma vizing_of_connected_fin {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (hstep : ∀ (m n : ℕ) (Gc : SimpleGraph (Fin m)) (Hc : SimpleGraph (Fin n)),
      Gc.Connected → Hc.Connected →
      Gc.dominationNumber * Hc.dominationNumber ≤ (Gc □ Hc).dominationNumber) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  refine vizing_of_connected_fin_left G H fun m Gc hGc => ?_
  rw [mul_comm, dominationNumber_boxProd_comm]
  refine vizing_of_connected_fin_left H Gc fun n Hc hHc => ?_
  rw [mul_comm, dominationNumber_boxProd_comm]
  exact hstep m n Gc Hc hGc hHc

/-- Hypothesis 1 (Barcalkin-German 1979): Vizing's inequality for connected graphs on
`Fin m` and `Fin n` when the first factor has domination number `2`. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    G.Connected → H.Connected →
    G.dominationNumber = 2 → 2 ≤ H.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- Hypothesis 2 (Jacobson-Kinch 1986 / Fink-Jacobson-Kinch-Roberts 1985): Vizing's
inequality when the first factor is a tree with domination number at least `3`. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    G.IsTree → H.Connected →
    3 ≤ G.dominationNumber → 3 ≤ H.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- Hypothesis 3 (open core): Vizing's inequality for connected non-tree graphs on
`Fin m` and `Fin n` with `3 ≤ γ(G) ≤ γ(H)` such that neither factor has a spanning
supergraph of equal domination number partitionable into as many cliques as its
domination number. -/
def H3 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    G.Connected → H.Connected →
    3 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    ¬ G.IsTree → ¬ H.IsTree →
    (¬ ∃ G' : SimpleGraph (Fin m), G ≤ G' ∧ G'.dominationNumber = G.dominationNumber ∧
      ∃ c : Fin m → Fin G'.dominationNumber, ∀ x y, x ≠ y → c x = c y → G'.Adj x y) →
    (¬ ∃ H' : SimpleGraph (Fin n), H ≤ H' ∧ H'.dominationNumber = H.dominationNumber ∧
      ∃ d : Fin n → Fin H'.dominationNumber, ∀ x y, x ≠ y → d x = d y → H'.Adj x y) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → H3 → type_of% @VizingConjecture.vizing_conjecture := by
  intro h1 h2 h3 α β _ _ _ _ G H
  refine vizing_of_connected_fin G H fun m n Gc Hc hGc hHc => ?_
  by_cases hG1 : Gc.dominationNumber ≤ 1
  · exact vizing_of_dominationNumber_le_one Gc Hc hG1
  by_cases hH1 : Hc.dominationNumber ≤ 1
  · rw [mul_comm, dominationNumber_boxProd_comm]
    exact vizing_of_dominationNumber_le_one Hc Gc hH1
  have hG2 : 2 ≤ Gc.dominationNumber := by omega
  have hH2 : 2 ≤ Hc.dominationNumber := by omega
  by_cases hBG : ∃ G' : SimpleGraph (Fin m), Gc ≤ G' ∧
      G'.dominationNumber = Gc.dominationNumber ∧
      ∃ c : Fin m → Fin G'.dominationNumber, ∀ x y, x ≠ y → c x = c y → G'.Adj x y
  · obtain ⟨G', hle, hγ, c, hcl⟩ := hBG
    exact barcalkin_german_supergraph Gc G' Hc hle hγ c hcl
  by_cases hBH : ∃ H' : SimpleGraph (Fin n), Hc ≤ H' ∧
      H'.dominationNumber = Hc.dominationNumber ∧
      ∃ d : Fin n → Fin H'.dominationNumber, ∀ x y, x ≠ y → d x = d y → H'.Adj x y
  · obtain ⟨H', hle, hγ, d, hcl⟩ := hBH
    rw [mul_comm, dominationNumber_boxProd_comm]
    exact barcalkin_german_supergraph Hc H' Gc hle hγ d hcl
  by_cases hGeq2 : Gc.dominationNumber = 2
  · exact h1 m n Gc Hc hGc hHc hGeq2 hH2
  by_cases hHeq2 : Hc.dominationNumber = 2
  · rw [mul_comm, dominationNumber_boxProd_comm]
    exact h1 n m Hc Gc hHc hGc hHeq2 hG2
  have hG3 : 3 ≤ Gc.dominationNumber := by omega
  have hH3 : 3 ≤ Hc.dominationNumber := by omega
  by_cases hGT : Gc.IsTree
  · exact h2 m n Gc Hc hGT hHc hG3 hH3
  by_cases hHT : Hc.IsTree
  · rw [mul_comm, dominationNumber_boxProd_comm]
    exact h2 n m Hc Gc hHT hGc hH3 hG3
  by_cases hleGH : Gc.dominationNumber ≤ Hc.dominationNumber
  · exact h3 m n Gc Hc hGc hHc hG3 hleGH hGT hHT hBG hBH
  · rw [mul_comm, dominationNumber_boxProd_comm]
    exact h3 n m Hc Gc hHc hGc hH3 (by omega) hHT hGT hBH hBG

end OMA.R_VizingConjecture_vizing_conjecture_R5
