import OMAStatements.S_arxiv_2207_02271_c2

namespace OMA.P_arxiv_2207_02271_c2
noncomputable section

open OMA.S_arxiv_2207_02271_c2
open scoped Classical

/-! ## Section 1: Basic graph, degree, matching, and disjoint-union helpers -/

private def deg {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  {w : V | G.Adj v w}.ncard

private lemma deg_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    deg G v = G.degree v := by
  unfold deg SimpleGraph.degree SimpleGraph.neighborFinset SimpleGraph.neighborSet
  rw [← Set.ncard_coe_finset]
  congr 1; ext w; simp

private lemma edgeCard_eq_card_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext e; simp

private lemma twice_edgeCard_eq_sum_deg {V : Type} [Fintype V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = ∑ v : V, deg G v := by
  rw [edgeCard_eq_card_edgeFinset]
  simp_rw [deg_eq_degree]
  exact (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm

/-- Build a matching subgraph from a partial involution `f : V → Option V`. -/
private def matchingOfInv {V : Type} (G : SimpleGraph V) (f : V → Option V)
    (hf_adj : ∀ u v, f u = some v → G.Adj u v)
    (hf_sym : ∀ u v, f u = some v → f v = some u) : G.Subgraph where
  verts := {u | (f u).isSome}
  Adj u v := f u = some v
  adj_sub := fun h => hf_adj _ _ h
  edge_vert := fun h => by simp [h]
  symm := ⟨fun _ _ h => hf_sym _ _ h⟩

private lemma matchingOfInv_isMatching {V : Type} (G : SimpleGraph V) (f : V → Option V)
    (hf_adj : ∀ u v, f u = some v → G.Adj u v)
    (hf_sym : ∀ u v, f u = some v → f v = some u) :
    (matchingOfInv G f hf_adj hf_sym).IsMatching := by
  intro v hv
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨w, hw, fun w' hw' => by
    change f v = some w' at hw'; rw [hw] at hw'; exact Option.some.inj hw'.symm⟩

private lemma two_mul_matching_edgeCard {V : Type} [Fintype V] {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) :
    2 * M.edgeSet.ncard = M.verts.ncard := by
  have h1 : 2 * M.edgeSet.ncard = ∑ v : M.verts, 1 := by
    let H : SimpleGraph M.verts := M.coe
    have hdeg : ∀ v : M.verts, deg H v = 1 := by
      intro v
      obtain ⟨w, hw, hu⟩ := hM v.2
      have hset : {u : M.verts | H.Adj v u} = {⟨w, M.edge_vert hw.symm⟩} := by
        ext u; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, H]
        constructor
        · intro h; exact Subtype.ext (hu u.1 h)
        · intro h; subst h; exact hw
      unfold deg; rw [hset, Set.ncard_singleton]
    have hsum := twice_edgeCard_eq_sum_deg H
    simp_rw [hdeg] at hsum
    have heq : H.edgeSet.ncard = M.edgeSet.ncard := by
      have himg : M.edgeSet = Sym2.map Subtype.val '' H.edgeSet :=
        (SimpleGraph.Subgraph.image_coe_edgeSet_coe M).symm
      rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    linarith
  rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
  simp

private lemma matchNum_bddAbove {V : Type} [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} := by
  haveI := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  have h := two_mul_matching_edgeCard M hM
  have hv : M.verts.ncard ≤ Fintype.card V := by
    calc M.verts.ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

private lemma matchNum_nonempty {V : Type} (G : SimpleGraph V) :
    {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}.Nonempty := by
  refine ⟨0, ⊥, ?_, by simp⟩
  intro v hv; exact (Set.notMem_empty v hv).elim

private lemma matching_card_le_matchNum {V : Type} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ matchNum G :=
  le_csSup (matchNum_bddAbove G) ⟨M, hM, rfl⟩

private lemma exists_max_matching {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = matchNum G :=
  Nat.sSup_mem (matchNum_nonempty G) (matchNum_bddAbove G)

private lemma matchNum_le_iff {V : Type} [Finite V] (G : SimpleGraph V) (m : ℕ) :
    matchNum G ≤ m ↔ ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m := by
  constructor
  · intro h M hM; exact le_trans (matching_card_le_matchNum hM) h
  · intro h
    obtain ⟨M, hM, hcard⟩ := exists_max_matching G
    rw [← hcard]; exact h M hM

private lemma card_of_isFactorCritical {V : Type} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hfc : IsFactorCritical G) :
    Fintype.card V = 2 * matchNum G + 1 := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨M0, hM0, hverts⟩ := hfc v0
  have h1 : 2 * M0.edgeSet.ncard = Fintype.card V - 1 := by
    rw [two_mul_matching_edgeCard M0 hM0, hverts, Set.ncard_compl, Set.ncard_singleton]
    simp [Nat.card_eq_fintype_card]
  have hle : M0.edgeSet.ncard ≤ matchNum G := matching_card_le_matchNum hM0
  obtain ⟨M1, hM1, hc1⟩ := exists_max_matching G
  have h2 := two_mul_matching_edgeCard M1 hM1
  have hv : M1.verts.ncard ≤ Fintype.card V := by
    calc M1.verts.ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

private lemma matching_edge_insert {V : Type} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {u v : V}
    (hadj : G.Adj u v) (hu : u ∉ M.verts) (hv : v ∉ M.verts) :
    ∃ M' : G.Subgraph, M'.IsMatching ∧ M'.edgeSet.ncard = M.edgeSet.ncard + 1 := by
  let M' : G.Subgraph := {
    verts := M.verts ∪ {u, v}
    Adj := fun a b => M.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    adj_sub := by
      rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact M.adj_sub h
      · exact hadj
      · exact hadj.symm
    edge_vert := by
      rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (M.edge_vert h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    symm := ⟨by
      rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (M.adj_symm h)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  }
  have hM' : M'.IsMatching := by
    intro a ha; rcases ha with ha | (rfl | rfl)
    · obtain ⟨w, hw, huniq⟩ := hM ha
      refine ⟨w, Or.inl hw, ?_⟩
      rintro w' (hw' | ⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact huniq w' hw'
      · exact (hu ha).elim
      · exact (hv ha).elim
    · refine ⟨v, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rintro w' (hw' | ⟨_, rfl⟩ | ⟨heq, _⟩)
      · exact (hu (M.edge_vert hw')).elim
      · rfl
      · exact (hadj.ne heq).elim
    · refine ⟨u, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      rintro w' (hw' | ⟨heq, _⟩ | ⟨_, rfl⟩)
      · exact (hv (M.edge_vert hw')).elim
      · exact (hadj.ne heq.symm).elim
      · rfl
  refine ⟨M', hM', ?_⟩
  have h2a := two_mul_matching_edgeCard M hM
  have h2b := two_mul_matching_edgeCard M' hM'
  have hvc : M'.verts.ncard = M.verts.ncard + 2 := by
    change (M.verts ∪ {u, v}).ncard = M.verts.ncard + 2
    rw [Set.ncard_union_eq]
    · rw [Set.ncard_pair hadj.ne]
    · rw [Set.disjoint_left]
      rintro x hx (rfl | rfl)
      · exact hu hx
      · exact hv hx
  omega

/-- Transport a graph property along an equivalence. -/
private lemma iso_transfer_admissible {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {d m : ℕ} (h : admissibleD G d m) : admissibleD H d m := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    apply h.1 (s.map e.symm.toEquiv.toEmbedding)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
      have hne' : x' ≠ y' := fun he => hne (by rw [he])
      exact e.symm.map_rel_iff.mpr (hs.1 hx' hy' hne')
    · simp [hs.2]
  · intro w
    have hset : {y | H.Adj w y} = e '' {x | G.Adj (e.symm w) x} := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hy; exact ⟨e.symm y, by simpa using e.symm.map_rel_iff.mpr hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa using e.map_rel_iff.mpr hx
    rw [hset, Set.ncard_image_of_injective _ e.injective]
    exact h.2.1 (e.symm w)
  · intro M hM
    let M0 : G.Subgraph := {
      verts := e ⁻¹' M.verts
      Adj := fun x y => M.Adj (e x) (e y)
      adj_sub := fun hxy => e.map_rel_iff.mp (M.adj_sub hxy)
      edge_vert := fun hxy => M.edge_vert hxy
      symm := ⟨fun _ _ hxy => M.adj_symm hxy⟩
    }
    have hM0 : M0.IsMatching := by
      intro x hx
      obtain ⟨w, hw, hu⟩ := hM hx
      exact ⟨e.symm w, by simpa [M0] using hw, fun w' hw' => by
        have := hu (e w') hw'; exact e.injective (by simpa using this)⟩
    have hcard : M.edgeSet.ncard = M0.edgeSet.ncard := by
      have himg : M.edgeSet = Sym2.map e '' M0.edgeSet := by
        ext p; induction p using Sym2.ind with
        | _ a b =>
          simp only [Set.mem_image, Sym2.exists, Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff',
            Prod.mk.injEq, Prod.swap_prod_mk, SimpleGraph.Subgraph.mem_edgeSet, M0]
          constructor
          · intro hp; exact ⟨e.symm a, e.symm b, by simpa using hp, Or.inl ⟨by simp, by simp⟩⟩
          · rintro ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact hxy
            · exact hxy.symm
      rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
    rw [hcard]; exact h.2.2 M0 hM0

private lemma iso_edgeCard {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : H.edgeSet = Sym2.map e '' G.edgeSet := by
    ext p; induction p using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_image, Sym2.exists, Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk, SimpleGraph.mem_edgeSet]
      constructor
      · intro hp; exact ⟨e.symm a, e.symm b, by simpa using e.symm.map_rel_iff.mpr hp,
          Or.inl ⟨by simp, by simp⟩⟩
      · rintro ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact e.map_rel_iff.mpr hxy
        · exact (e.map_rel_iff.mpr hxy).symm
  rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma isMaxEdges_of_fin_witness {V : Type} [Fintype V] {d m f : ℕ}
    (hub : ∀ (W : Type) [Finite W] (G : SimpleGraph W), admissibleD G d m → G.edgeSet.ncard ≤ f)
    (G : SimpleGraph V) (hadm : admissibleD G d m) (hec : G.edgeSet.ncard = f) :
    IsMaxEdges d m f := by
  refine ⟨hub, Fintype.card V, ?_⟩
  let eqv := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.map eqv.toEmbedding G
  let iso : G ≃g H := {
    toEquiv := eqv
    map_rel_iff' := fun {a b} => by
      simp only [H, SimpleGraph.map_adj']
      constructor
      · rintro ⟨_, x, y, hxy, hx, hy⟩; rwa [eqv.injective hx, eqv.injective hy] at hxy
      · intro hab; exact ⟨eqv.injective.ne hab.ne, a, b, hab, rfl, rfl⟩
  }
  exact ⟨H, iso_transfer_admissible iso hadm, by rw [← iso_edgeCard iso, hec]⟩

/-- Disjoint union of two simple graphs. -/
private def dunion {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr a, Sum.inr b => H.Adj a b
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact H.adj_symm h⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl a => exact G.loopless.irrefl a h
    | inr b => exact H.loopless.irrefl b h⟩

private lemma dunion_cliqueFree {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3) : (dunion G H).CliqueFree 3 := by
  intro s hs
  have hcard : s.card = 3 := hs.2
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h1 : (dunion G H).Adj a b := hs.1 (by simp) (by simp) hab
  have h2 : (dunion G H).Adj b c := hs.1 (by simp) (by simp) hbc
  have h3 : (dunion G H).Adj a c := hs.1 (by simp) (by simp) hac
  cases a <;> cases b <;> cases c <;> simp [dunion] at h1 h2 h3
  · rename_i x y z
    apply hG ({x, y, z} : Finset V)
    refine ⟨?_, Finset.card_eq_three.mpr ⟨x, y, z, by simpa using hab, by simpa using hac, by simpa using hbc, rfl⟩⟩
    intro u hu v hv hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm
  · rename_i x y z
    apply hH ({x, y, z} : Finset W)
    refine ⟨?_, Finset.card_eq_three.mpr ⟨x, y, z, by simpa using hab, by simpa using hac, by simpa using hbc, rfl⟩⟩
    intro u hu v hv hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm

private lemma dunion_deg {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    (∀ v : V, deg (dunion G H) (Sum.inl v) = deg G v) ∧
    (∀ w : W, deg (dunion G H) (Sum.inr w) = deg H w) := by
  constructor
  · intro v; unfold deg
    have hset : {y : V ⊕ W | (dunion G H).Adj (Sum.inl v) y} = Sum.inl '' {x | G.Adj v x} := by
      ext y; cases y <;> simp only [Set.mem_setOf_eq, Set.mem_image, dunion, reduceCtorEq, and_false,
        exists_false, Sum.inl.injEq, exists_eq_right]
    rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]
  · intro w; unfold deg
    have hset : {y : V ⊕ W | (dunion G H).Adj (Sum.inr w) y} = Sum.inr '' {x | H.Adj w x} := by
      ext y; cases y <;> simp only [Set.mem_setOf_eq, Set.mem_image, dunion, reduceCtorEq, and_false,
        exists_false, Sum.inr.injEq, exists_eq_right]
    rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma dunion_edgeCard {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (dunion G H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  have h := twice_edgeCard_eq_sum_deg (dunion G H)
  rw [Fintype.sum_sum_type] at h
  simp_rw [(dunion_deg G H).1, (dunion_deg G H).2] at h
  have h1 := twice_edgeCard_eq_sum_deg G
  have h2 := twice_edgeCard_eq_sum_deg H
  omega

private lemma dunion_matchNum_le {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {m1 m2 : ℕ}
    (h1 : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m1)
    (h2 : ∀ M : H.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m2) :
    ∀ M : (dunion G H).Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m1 + m2 := by
  intro M hM
  let M1 : G.Subgraph := {
    verts := Sum.inl ⁻¹' M.verts
    Adj := fun a b => M.Adj (Sum.inl a) (Sum.inl b)
    adj_sub := fun h => M.adj_sub h
    edge_vert := fun h => M.edge_vert h
    symm := ⟨fun _ _ h => M.adj_symm h⟩
  }
  let M2 : H.Subgraph := {
    verts := Sum.inr ⁻¹' M.verts
    Adj := fun a b => M.Adj (Sum.inr a) (Sum.inr b)
    adj_sub := fun h => M.adj_sub h
    edge_vert := fun h => M.edge_vert h
    symm := ⟨fun _ _ h => M.adj_symm h⟩
  }
  have hM1 : M1.IsMatching := by
    intro a ha; obtain ⟨w, hw, hu⟩ := hM ha
    cases w with
    | inl b => exact ⟨b, hw, fun b' hb' => Sum.inl.inj (hu _ hb')⟩
    | inr b => exact (M.adj_sub hw).elim
  have hM2 : M2.IsMatching := by
    intro a ha; obtain ⟨w, hw, hu⟩ := hM ha
    cases w with
    | inl b => exact (M.adj_sub hw).elim
    | inr b => exact ⟨b, hw, fun b' hb' => Sum.inr.inj (hu _ hb')⟩
  have hvc : M.verts.ncard = M1.verts.ncard + M2.verts.ncard := by
    have hun : M.verts = (Sum.inl '' M1.verts) ∪ (Sum.inr '' M2.verts) := by
      ext x; cases x <;> simp [M1, M2]
    rw [hun, Set.ncard_union_eq]
    · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
    · rw [Set.disjoint_left]; rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩; cases h
  have := two_mul_matching_edgeCard M hM
  have := two_mul_matching_edgeCard M1 hM1
  have := two_mul_matching_edgeCard M2 hM2
  have := h1 M1 hM1
  have := h2 M2 hM2
  omega

private lemma dunion_admissible {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {d m1 m2 : ℕ}
    (hG : admissibleD G d m1) (hH : admissibleD H d m2) :
    admissibleD (dunion G H) d (m1 + m2) := by
  refine ⟨dunion_cliqueFree hG.1 hH.1, ?_, dunion_matchNum_le G H hG.2.2 hH.2.2⟩
  intro x; cases x with
  | inl v => change deg (dunion G H) (Sum.inl v) ≤ d; rw [(dunion_deg G H).1]; exact hG.2.1 v
  | inr w => change deg (dunion G H) (Sum.inr w) ≤ d; rw [(dunion_deg G H).2]; exact hH.2.1 w

/-- The `d`-star `K_{1, d}` on `Fin (d + 1)`. -/
private def starGraph (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj a b := (a.1 = 0 ∧ b.1 ≠ 0) ∨ (a.1 ≠ 0 ∧ b.1 = 0)
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h2 h1; exact h1 h2⟩

private lemma starGraph_admissible (d : ℕ) :
    admissibleD (starGraph d) d 1 ∧ (starGraph d).edgeSet.ncard = d := by
  have hcf : (starGraph d).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 := hs.1 (by simp) (by simp) hab
    have h2 := hs.1 (by simp) (by simp) hbc
    have h3 := hs.1 (by simp) (by simp) hac
    simp only [starGraph] at h1 h2 h3
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases h3 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hdeg : ∀ v : Fin (d + 1), deg (starGraph d) v = if v.1 = 0 then d else 1 := by
    intro v
    by_cases hv : v.1 = 0
    · simp only [hv, ↓reduceIte, deg]
      have hset : {w : Fin (d + 1) | (starGraph d).Adj v w} = {v}ᶜ := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff, starGraph, hv,
          Fin.ext_iff, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      rw [hset, Set.ncard_compl, Set.ncard_singleton]
      simp [Nat.card_eq_fintype_card]
    · simp only [hv, ↓reduceIte, deg]
      have hset : {w : Fin (d + 1) | (starGraph d).Adj v w} = {⟨0, Nat.succ_pos d⟩} := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, starGraph, hv,
          Fin.ext_iff, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      rw [hset, Set.ncard_singleton]
  have hmatch : ∀ M : (starGraph d).Subgraph, M.IsMatching → M.edgeSet.ncard ≤ 1 := by
    intro M hM
    have hsub : M.verts.ncard ≤ 2 := by
      let v0 : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
      by_cases hv0 : v0 ∈ M.verts
      · obtain ⟨w, hw, hu⟩ := hM hv0
        have hverts : M.verts ⊆ {v0, w} := by
          intro x hx
          obtain ⟨y, hy, _⟩ := hM hx
          have hadj := M.adj_sub hy
          simp only [starGraph] at hadj
          rcases hadj with ⟨hx0, _⟩ | ⟨_, hy0⟩
          · exact Or.inl (Fin.ext hx0)
          · have : y = v0 := Fin.ext hy0
            rw [this] at hy
            exact Or.inr (hu x hy.symm)
        calc M.verts.ncard ≤ ({v0, w} : Set _).ncard := Set.ncard_le_ncard hverts
          _ ≤ 2 := le_trans (Set.ncard_insert_le v0 {w}) (by simp)
      · have hverts : M.verts = ∅ := by
          ext x; simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          obtain ⟨y, hy, _⟩ := hM hx
          have hadj := M.adj_sub hy
          simp only [starGraph] at hadj
          rcases hadj with ⟨hx0, _⟩ | ⟨_, hy0⟩
          · exact hv0 (by convert hx using 1; exact Fin.ext hx0.symm)
          · exact hv0 (by convert M.edge_vert hy.symm using 1; exact Fin.ext hy0.symm)
        rw [hverts, Set.ncard_empty]; omega
    have := two_mul_matching_edgeCard M hM
    omega
  have hec : (starGraph d).edgeSet.ncard = d := by
    have h := twice_edgeCard_eq_sum_deg (starGraph d)
    simp_rw [hdeg] at h
    have hsum : ∑ v : Fin (d + 1), (if v.1 = 0 then d else 1) = 2 * d := by
      rw [Fin.sum_univ_succ]
      simp [Nat.succ_ne_zero]
      omega
    omega
  refine ⟨⟨hcf, ?_, hmatch⟩, hec⟩
  intro v; change deg (starGraph d) v ≤ d; rw [hdeg v]
  split_ifs with hv
  · exact le_rfl
  · by_cases hd : d = 0
    · omega
    · omega

/-- Empty graph on `Fin 0`. -/
private def emptyGraph : SimpleGraph (Fin 0) := ⊥

private lemma emptyGraph_admissible (d : ℕ) :
    admissibleD emptyGraph d 0 ∧ emptyGraph.edgeSet.ncard = 0 := by
  refine ⟨⟨?_, fun v => Fin.elim0 v, ?_⟩, ?_⟩
  · intro s hs; have := hs.2; have hle : s.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ s
    have h0 : Fintype.card (Fin 0) = 0 := Fintype.card_fin 0
    omega
  · intro M _; have : M.edgeSet = ∅ := Set.eq_empty_of_forall_notMem (fun e => by
      induction e using Sym2.ind with | _ a _ => exact Fin.elim0 a)
    simp [this]
  · have : emptyGraph.edgeSet = ∅ := Set.eq_empty_of_forall_notMem (fun e => by
      induction e using Sym2.ind with | _ a _ => exact Fin.elim0 a)
    simp [this]

/-- Combine `k` copies of `H` (`admissibleD H d m0`, `ec`) via recursion. -/
private lemma exists_copies {d m0 ec : ℕ} (k : ℕ)
    (h : ∃ (n : ℕ) (H : SimpleGraph (Fin n)), admissibleD H d m0 ∧ H.edgeSet.ncard = ec) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), admissibleD G d (k * m0) ∧ G.edgeSet.ncard = k * ec := by
  induction k with
  | zero => exact ⟨0, emptyGraph, by simpa using emptyGraph_admissible d⟩
  | succ k ih =>
    obtain ⟨n1, G1, ha1, he1⟩ := ih
    obtain ⟨n2, H, ha2, he2⟩ := h
    let eqv := Fintype.equivFin (Fin n1 ⊕ Fin n2)
    let U := dunion G1 H
    let G' : SimpleGraph (Fin (Fintype.card (Fin n1 ⊕ Fin n2))) := SimpleGraph.map eqv.toEmbedding U
    let iso : U ≃g G' := {
    toEquiv := eqv
    map_rel_iff' := fun {a b} => by
      simp only [G', SimpleGraph.map_adj']
      constructor
      · rintro ⟨_, x, y, hxy, hx, hy⟩; rwa [eqv.injective hx, eqv.injective hy] at hxy
      · intro hab; exact ⟨eqv.injective.ne hab.ne, a, b, hab, rfl, rfl⟩
  }
    refine ⟨Fintype.card (Fin n1 ⊕ Fin n2), G', ?_, ?_⟩
    · have haU := dunion_admissible ha1 ha2
      rw [show k * m0 + m0 = (k + 1) * m0 by ring] at haU
      exact iso_transfer_admissible iso haU
    · rw [← iso_edgeCard iso, dunion_edgeCard, he1, he2]; ring

private lemma exists_combine {d m1 m2 e1 e2 : ℕ}
    (h1 : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), admissibleD G d m1 ∧ G.edgeSet.ncard = e1)
    (h2 : ∃ (n : ℕ) (H : SimpleGraph (Fin n)), admissibleD H d m2 ∧ H.edgeSet.ncard = e2) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), admissibleD G d (m1 + m2) ∧ G.edgeSet.ncard = e1 + e2 := by
  obtain ⟨n1, G1, ha1, he1⟩ := h1
  obtain ⟨n2, G2, ha2, he2⟩ := h2
  let eqv := Fintype.equivFin (Fin n1 ⊕ Fin n2)
  let U := dunion G1 G2
  let G' : SimpleGraph (Fin (Fintype.card (Fin n1 ⊕ Fin n2))) := SimpleGraph.map eqv.toEmbedding U
  let iso : U ≃g G' := {
    toEquiv := eqv
    map_rel_iff' := fun {a b} => by
      simp only [G', SimpleGraph.map_adj']
      constructor
      · rintro ⟨_, x, y, hxy, hx, hy⟩; rwa [eqv.injective hx, eqv.injective hy] at hxy
      · intro hab; exact ⟨eqv.injective.ne hab.ne, a, b, hab, rfl, rfl⟩
  }
  exact ⟨_, G', iso_transfer_admissible iso (dunion_admissible ha1 ha2), by
    rw [← iso_edgeCard iso, dunion_edgeCard, he1, he2]⟩

private lemma exists_stars (d r : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), admissibleD G d r ∧ G.edgeSet.ncard = d * r := by
  have h := exists_copies (d := d) (m0 := 1) (ec := d) r ⟨d + 1, starGraph d, starGraph_admissible d⟩
  simpa [mul_comm] using h

/-! ## Section 2: Gallai's Lemma via alternating trails -/

/-- Noncomputable partner function of a matching. -/
private noncomputable def partner {V : Type} {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching) (v : V) :
    Option V :=
  if h : v ∈ M.verts then some (hM h).choose else none

private lemma partner_eq_some_iff {V : Type} {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {v w : V} : partner M hM v = some w ↔ M.Adj v w := by
  unfold partner
  split_ifs with hv
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact (hM hv).choose_spec.1
    · intro h; exact ((hM hv).choose_spec.2 w h).symm
  · simp only [reduceCtorEq, false_iff]
    intro h; exact hv (M.edge_vert h)

private lemma partner_isSome_iff {V : Type} {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {v : V} : (partner M hM v).isSome ↔ v ∈ M.verts := by
  unfold partner; split_ifs with hv <;> simp [hv]

private lemma partner_symm {V : Type} {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {v w : V} (h : partner M hM v = some w) : partner M hM w = some v :=
  (partner_eq_some_iff hM).mpr ((partner_eq_some_iff hM).mp h).symm

/-- Alternating step sequence starting at `u`: step `i` uses `f (decide (Even i))`. -/
private def altSeq {V : Type} (f : Bool → V → Option V) (u : V) : ℕ → Option V
  | 0 => some u
  | i + 1 => match altSeq f u i with
    | none => none
    | some x => f (decide (Even i)) x

/-- Simple inductive proof of the alternating-trail invariant. -/
private lemma alt_trail_spec {V : Type} [Fintype V] {G : SimpleGraph V}
    (M M' : G.Subgraph) (hM : M.IsMatching) (hM' : M'.IsMatching)
    (hmaxM : M.edgeSet.ncard = matchNum G) (hmaxM' : M'.edgeSet.ncard = matchNum G)
    {u : V} (hu_notM : u ∉ M.verts) (hu_inM' : u ∈ M'.verts) :
    ∃ (L : ℕ) (v : ℕ → V),
      v 0 = u ∧
      Even L ∧ 2 ≤ L ∧
      (∀ i j, i ≤ L → j ≤ L → v i = v j → i = j) ∧
      (∀ i, i < L → (Even i → M'.Adj (v i) (v (i + 1))) ∧ (Odd i → M.Adj (v i) (v (i + 1)))) ∧
      v L ∈ M.verts ∧ v L ∉ M'.verts := by
  let f : Bool → V → Option V := fun b x => if b then partner M' hM' x else partner M hM x
  have hsym : ∀ b x y, f b x = some y → f b y = some x := by
    intro b x y h; cases b <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact partner_symm hM h
    · exact partner_symm hM' h
  let seq := altSeq f u
  have hseq_some_prev : ∀ i x, seq (i + 1) = some x → ∃ y, seq i = some y ∧ f (decide (Even i)) y = some x := by
    intro i x h; dsimp only [seq] at h; rw [altSeq] at h
    cases hi : altSeq f u i with
    | none => simp [hi] at h
    | some y => simp [hi] at h; exact ⟨y, hi, h⟩
  have hnodup : ∀ j, ∀ i, i < j → ∀ x, seq i = some x → seq j ≠ some x := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro i hij x hsi hsj
      cases j with
      | zero => omega
      | succ j' =>
        obtain ⟨y, hsy, hstep⟩ := hseq_some_prev j' x hsj
        cases i with
        | zero =>
          simp only [seq, altSeq, Option.some.injEq] at hsi; subst hsi
          by_cases he : Even j'
          · simp only [he, decide_true, f, ↓reduceIte] at hstep
            have h1 : seq 1 = some y := by
              simp [seq, altSeq, f, partner_symm hM' hstep]
            by_cases hj1 : j' = 0
            · subst hj1; simp [seq, altSeq] at hsy; subst hsy
              exact M'.loopless.irrefl _ ((partner_eq_some_iff hM').mp hstep)
            · by_cases hj2 : j' = 1
              · subst hj2; exact absurd he (by decide)
              · exact ih j' (Nat.lt_succ_self j') 1 (by omega) y h1 hsy
          · simp only [he, decide_false, f, Bool.false_eq_true, ↓reduceIte] at hstep
            exact hu_notM (M.edge_vert ((partner_eq_some_iff hM).mp hstep).symm)
        | succ i' =>
          obtain ⟨z, hsz, hstepi⟩ := hseq_some_prev i' x hsi
          by_cases hpar : Even i' ↔ Even j'
          · have hdec : decide (Even i') = decide (Even j') := by simp [hpar]
            rw [← hdec] at hstep
            have hyz : y = z := by
              have h1 := hsym _ _ _ hstepi
              have h2 := hsym _ _ _ hstep
              rw [h1] at h2; exact Option.some.inj h2.symm
            subst hyz
            exact ih j' (Nat.lt_succ_self j') i' (by omega) y hsz hsy
          · by_cases hj1 : j' = i' + 1
            · subst hj1; rw [hsi] at hsy; cases Option.some.inj hsy
              have hadj : G.Adj x x := by
                cases hb : decide (Even (i' + 1)) <;> simp only [hb, f, Bool.false_eq_true, ↓reduceIte] at hstep
                · exact M.adj_sub ((partner_eq_some_iff hM).mp hstep)
                · exact M'.adj_sub ((partner_eq_some_iff hM').mp hstep)
              exact G.loopless.irrefl x hadj
            · have hi2_eq : decide (Even (i' + 1)) = decide (Even j') := by
                have : Even (i' + 1) ↔ ¬ Even i' := Nat.even_add_one
                have : Even (i' + 1) ↔ Even j' := by simp only [this]; tauto
                simp [this]
              have hsi2 : seq (i' + 2) = some y := by
                change (match altSeq f u (i' + 1) with | none => none | some a => f (decide (Even (i' + 1))) a) = some y
                change altSeq f u (i' + 1) = some x at hsi
                rw [hsi, hi2_eq]; exact hsym _ _ _ hstep
              have hj_gt : i' + 2 < j' := by
                have hne2 : j' ≠ i' + 2 := by
                  intro he; subst he; exact hpar (by simp [Nat.even_add])
                omega
              exact ih j' (Nat.lt_succ_self j') (i' + 2) hj_gt y hsi2 hsy
  have hstop : ∃ k, seq k = none := by
    by_contra hall; push Not at hall
    have hex : ∀ i : Fin (Fintype.card V + 1), ∃ x, seq i.1 = some x :=
      fun i => Option.ne_none_iff_exists'.mp (hall i.1)
    let g : Fin (Fintype.card V + 1) → V := fun i => (hex i).choose
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hnodup j.1 i.1 hlt (g i) (hex i).choose_spec (hij ▸ (hex j).choose_spec)
      · exact hnodup i.1 j.1 hgt (g j) (hex j).choose_spec (hij.symm ▸ (hex i).choose_spec)
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard
  let K := Nat.find hstop
  have hK_none : seq K = none := Nat.find_spec hstop
  have hK_prev : ∀ i, i < K → (seq i).isSome := by
    intro i hi; exact Option.isSome_iff_ne_none.mpr (Nat.find_min hstop hi)
  have hK_pos : 1 ≤ K := by
    by_contra h0; push Not at h0
    have : K = 0 := by omega
    rw [this] at hK_none; simp [seq, altSeq] at hK_none
  let L := K - 1
  have hKL : K = L + 1 := by omega
  let v : ℕ → V := fun i => if h : i ≤ L then (Option.isSome_iff_exists.mp (hK_prev i (by omega))).choose else u
  have hv_spec : ∀ i, i ≤ L → seq i = some (v i) := by
    intro i hi; simp only [v, hi, ↓reduceDIte]
    exact (Option.isSome_iff_exists.mp (hK_prev i (by omega))).choose_spec
  have hv0 : v 0 = u := by
    have h := hv_spec 0 (Nat.zero_le L); simp only [seq, altSeq, Option.some.injEq] at h; exact h.symm
  have hvinj : ∀ i j, i ≤ L → j ≤ L → v i = v j → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnodup j i hlt (v i) (hv_spec i hi) (heq ▸ hv_spec j hj)
    · exact hnodup i j hgt (v j) (hv_spec j hj) (heq.symm ▸ hv_spec i hi)
  have hstep : ∀ i, i < L → (Even i → M'.Adj (v i) (v (i + 1))) ∧ (Odd i → M.Adj (v i) (v (i + 1))) := by
    intro i hi
    have hs1 := hv_spec i (by omega)
    have hs2 := hv_spec (i + 1) (by omega)
    obtain ⟨y, hsy, hst⟩ := hseq_some_prev i (v (i + 1)) hs2
    rw [hs1] at hsy; cases Option.some.inj hsy
    constructor
    · intro he; simp only [f, he, decide_true, ↓reduceIte] at hst; exact (partner_eq_some_iff hM').mp hst
    · intro ho; have hne : ¬ Even i := Nat.not_even_iff_odd.mpr ho
      simp only [f, hne, decide_false, Bool.false_eq_true, ↓reduceIte] at hst
      exact (partner_eq_some_iff hM).mp hst
  have hL_pos : 1 ≤ L := by
    by_contra h0; push Not at h0
    have hL0 : L = 0 := by omega
    rw [hKL, hL0] at hK_none
    simp only [seq, altSeq, Even.zero, decide_true, f, ↓reduceIte] at hK_none
    exact absurd ((partner_isSome_iff hM').mpr hu_inM') (by simp [hK_none])
  have hL_end : f (decide (Even L)) (v L) = none := by
    rw [hKL] at hK_none
    change (match altSeq f u L with | none => none | some x => f (decide (Even L)) x) = none at hK_none
    have hvL : altSeq f u L = some (v L) := hv_spec L le_rfl
    rw [hvL] at hK_none; exact hK_none
  -- Show L cannot be odd (otherwise we augment M along v 0 .. v L!)
  have hL_even : Even L := by
    by_contra hodd_L
    have hodd : Odd L := Nat.not_even_iff_odd.mp hodd_L
    -- Build new partner function swapping edges of v 0..v L into M
    let g : V → Option V := fun x =>
      if h : ∃ i, i ≤ L ∧ v i = x then
        let i := h.choose
        if Even i then some (v (i + 1)) else some (v (i - 1))
      else partner M hM x
    have hg_adj : ∀ a b, g a = some b → G.Adj a b := by
      intro a b hab; simp only [g] at hab
      split_ifs at hab with h he
      · cases Option.some.inj hab
        have hi := h.choose_spec
        have hlt : h.choose < L := by
          by_contra hge; have : h.choose = L := by omega
          rw [this] at he; exact hodd_L he
        have hst := M'.adj_sub ((hstep h.choose hlt).1 he)
        rwa [hi.2] at hst
      · cases Option.some.inj hab
        have hi := h.choose_spec
        have ho : Odd h.choose := Nat.not_even_iff_odd.mp he
        have hpos : 1 ≤ h.choose := by rcases ho with ⟨t, ht⟩; omega
        have he_prev : Even (h.choose - 1) := by rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
        have hlt : h.choose - 1 < L := by omega
        have hst := (hstep (h.choose - 1) hlt).1 he_prev
        rw [show h.choose - 1 + 1 = h.choose by omega] at hst
        have hst' := (M'.adj_sub hst).symm
        rwa [hi.2] at hst'
      · exact M.adj_sub ((partner_eq_some_iff hM).mp hab)
    have hmem_other : ∀ {a b}, (∀ i, i ≤ L → v i ≠ a) → partner M hM a = some b →
        ∀ i, i ≤ L → v i ≠ b := by
      intro a b hna hpa i hi heq; subst heq
      by_cases hi0 : i = 0
      · subst hi0; rw [hv0] at hpa; exact hu_notM (M.edge_vert ((partner_eq_some_iff hM).mp hpa).symm)
      · by_cases hiL : i = L
        · subst hiL; simp only [f, hodd_L, decide_false, Bool.false_eq_true, ↓reduceIte] at hL_end
          have hrev := partner_symm hM hpa; rw [hrev] at hL_end; cases hL_end
        · by_cases he : Even i
          · have hpos : 1 ≤ i := by rcases he with ⟨t, ht⟩; omega
            have ho : Odd (i - 1) := by rcases he with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
            have hst := (hstep (i - 1) (by omega)).2 ho
            rw [show i - 1 + 1 = i by omega] at hst
            have h1 := partner_symm hM hpa
            have h2 := (partner_eq_some_iff hM).mpr hst.symm
            rw [h1] at h2; exact hna (i - 1) (by omega) (Option.some.inj h2.symm)
          · have ho : Odd i := Nat.not_even_iff_odd.mp he
            have hst := (hstep i (by omega)).2 ho
            have h1 := partner_symm hM hpa
            have h2 := (partner_eq_some_iff hM).mpr hst
            rw [h1] at h2; exact hna (i + 1) (by omega) (Option.some.inj h2.symm)
    have hg_sym : ∀ a b, g a = some b → g b = some a := by
      intro a b hab; simp only [g] at hab ⊢
      split_ifs at hab with h he
      · cases Option.some.inj hab
        have hi := h.choose_spec
        have hlt : h.choose < L := by
          by_contra hge; have : h.choose = L := by omega
          rw [this] at he; exact hodd_L he
        have hb : ∃ j, j ≤ L ∧ v j = v (h.choose + 1) := ⟨h.choose + 1, by omega, rfl⟩
        rw [dif_pos hb]
        have hjeq : hb.choose = h.choose + 1 :=
          hvinj _ _ hb.choose_spec.1 (by omega) hb.choose_spec.2
        have hne : ¬ Even hb.choose := by rw [hjeq]; exact Nat.even_add_one.not.mpr (by simpa using he)
        rw [if_neg hne, hjeq, Nat.add_sub_cancel, hi.2]
      · cases Option.some.inj hab
        have hi := h.choose_spec
        have ho : Odd h.choose := Nat.not_even_iff_odd.mp he
        have hpos : 1 ≤ h.choose := by rcases ho with ⟨t, ht⟩; omega
        have hb : ∃ j, j ≤ L ∧ v j = v (h.choose - 1) := ⟨h.choose - 1, by omega, rfl⟩
        rw [dif_pos hb]
        have hjeq : hb.choose = h.choose - 1 :=
          hvinj _ _ hb.choose_spec.1 (by omega) hb.choose_spec.2
        have hje : Even hb.choose := by rw [hjeq]; rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
        rw [if_pos hje, hjeq, show h.choose - 1 + 1 = h.choose by omega, hi.2]
      · have hna : ∀ i, i ≤ L → v i ≠ a := fun i hi heq => h ⟨i, hi, heq⟩
        have hnb := hmem_other hna hab
        have hnex : ¬ ∃ i, i ≤ L ∧ v i = b := fun ⟨i, hi, heq⟩ => hnb i hi heq
        rw [dif_neg hnex]; exact partner_symm hM hab
    let Mnew := matchingOfInv G g hg_adj hg_sym
    have hMnew : Mnew.IsMatching := matchingOfInv_isMatching G g hg_adj hg_sym
    have hverts_eq : Mnew.verts = M.verts ∪ {u, v L} := by
      ext x; simp only [Mnew, matchingOfInv, Set.mem_setOf_eq, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, g]
      by_cases hx : ∃ i, i ≤ L ∧ v i = x
      · rw [dif_pos hx]
        have hsome : (if Even hx.choose then some (v (hx.choose + 1)) else some (v (hx.choose - 1))).isSome = true := by
          split_ifs <;> rfl
        simp only [hsome, true_iff]
        obtain ⟨hi, hix⟩ := hx.choose_spec
        by_cases hi0 : hx.choose = 0
        · right; left; rw [← hix, hi0, hv0]
        · by_cases hiL : hx.choose = L
          · right; right; rw [← hix, hiL]
          · left
            by_cases he : Even hx.choose
            · have ho : Odd (hx.choose - 1) := by rcases he with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
              have hst := (hstep (hx.choose - 1) (by omega)).2 ho
              rw [show hx.choose - 1 + 1 = hx.choose by omega] at hst
              exact hix ▸ M.edge_vert hst.symm
            · have ho : Odd hx.choose := Nat.not_even_iff_odd.mp he
              exact hix ▸ M.edge_vert ((hstep hx.choose (by omega)).2 ho)
      · rw [dif_neg hx, partner_isSome_iff hM]
        constructor
        · intro hm; exact Or.inl hm
        · rintro (hm | rfl | rfl)
          · exact hm
          · exact (hx ⟨0, Nat.zero_le L, hv0⟩).elim
          · exact (hx ⟨L, le_rfl, rfl⟩).elim
    have hL_notM : v L ∉ M.verts := by
      intro hm; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((partner_isSome_iff hM).mpr hm)
      simp only [f, hodd_L, decide_false, Bool.false_eq_true, ↓reduceIte] at hL_end
      rw [hL_end] at hw; cases hw
    have hu_ne_vL : u ≠ v L := by
      intro heq; rw [← hv0] at heq; have := hvinj 0 L (Nat.zero_le L) le_rfl heq; omega
    have h2a := two_mul_matching_edgeCard M hM
    have h2b := two_mul_matching_edgeCard Mnew hMnew
    have hvc : Mnew.verts.ncard = M.verts.ncard + 2 := by
      rw [hverts_eq, Set.ncard_union_eq]
      · rw [Set.ncard_pair hu_ne_vL]
      · rw [Set.disjoint_left]; rintro _ hx (rfl | rfl)
        · exact hu_notM hx
        · exact hL_notM hx
    have hle := matching_card_le_matchNum hMnew
    omega
  have hL_ge2 : 2 ≤ L := by rcases hL_even with ⟨t, ht⟩; omega
  have hL_notM' : v L ∉ M'.verts := by
    simp only [f, hL_even, decide_true, ↓reduceIte] at hL_end
    intro hm; exact absurd ((partner_isSome_iff hM').mpr hm) (by simp [hL_end])
  have hL_inM : v L ∈ M.verts := by
    have ho : Odd (L - 1) := by rcases hL_even with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
    have hst := (hstep (L - 1) (by omega)).2 ho
    rw [show L - 1 + 1 = L by omega] at hst
    exact M.edge_vert hst.symm
  exact ⟨L, v, hv0, hL_even, hL_ge2, hvinj, hstep, hL_inM, hL_notM'⟩

/-- Swap `M'` along an even alternating trail starting at `u` (`M`-unmatched, `M'`-matched)
and ending at `w` (`M`-matched, `M'`-unmatched), producing a matching `M''` of the same size
missing `u` and keeping every other `M'`-unmatched vertex `x ≠ w` unmatched. -/
private lemma alt_trail_swap {V : Type} [Fintype V] {G : SimpleGraph V}
    (M M' : G.Subgraph) (hM : M.IsMatching) (hM' : M'.IsMatching)
    {L : ℕ} {v : ℕ → V} (hLeven : Even L) (hLge2 : 2 ≤ L)
    (hvinj : ∀ i j, i ≤ L → j ≤ L → v i = v j → i = j)
    (hstep : ∀ i, i < L → (Even i → M'.Adj (v i) (v (i + 1))) ∧ (Odd i → M.Adj (v i) (v (i + 1))))
    (h0_notM : v 0 ∉ M.verts) (hL_notM' : v L ∉ M'.verts) :
    ∃ M'' : G.Subgraph, M''.IsMatching ∧ M''.edgeSet.ncard = M'.edgeSet.ncard ∧
      v 0 ∉ M''.verts ∧ ∀ x, x ∉ M'.verts → x ≠ v L → x ∉ M''.verts := by
  let g : V → Option V := fun x =>
    if h : ∃ i, i ≤ L ∧ v i = x then
      let i := h.choose
      if i = 0 then none
      else if Odd i then some (v (i + 1)) else some (v (i - 1))
    else partner M' hM' x
  have hg_adj : ∀ a b, g a = some b → G.Adj a b := by
    intro a b hab; simp only [g] at hab
    split_ifs at hab with h h0 ho
    · cases Option.some.inj hab
      have hi := h.choose_spec
      have hlt : h.choose < L := by
        by_contra hge; have : h.choose = L := by omega
        rw [this] at ho; exact (Nat.not_odd_iff_even.mpr hLeven) ho
      have hst := M.adj_sub ((hstep h.choose hlt).2 ho)
      rwa [hi.2] at hst
    · cases Option.some.inj hab
      have hi := h.choose_spec
      have he : Even h.choose := Nat.not_odd_iff_even.mp ho
      have hpos : 2 ≤ h.choose := by rcases he with ⟨t, ht⟩; omega
      have ho_prev : Odd (h.choose - 1) := by rcases he with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
      have hst := (hstep (h.choose - 1) (by omega)).2 ho_prev
      rw [show h.choose - 1 + 1 = h.choose by omega] at hst
      have hst' := (M.adj_sub hst).symm
      rwa [hi.2] at hst'
    · exact M'.adj_sub ((partner_eq_some_iff hM').mp hab)
  have hmem_other : ∀ {a b}, (∀ i, i ≤ L → v i ≠ a) → partner M' hM' a = some b →
      ∀ i, i ≤ L → v i ≠ b := by
    intro a b hna hpa i hi heq; subst heq
    by_cases hiL : i = L
    · subst hiL; exact hL_notM' (M'.edge_vert ((partner_eq_some_iff hM').mp hpa).symm)
    · by_cases he : Even i
      · have hst := (hstep i (by omega)).1 he
        have h1 := partner_symm hM' hpa
        have h2 := (partner_eq_some_iff hM').mpr hst
        rw [h1] at h2; exact hna (i + 1) (by omega) (Option.some.inj h2.symm)
      · have ho : Odd i := Nat.not_even_iff_odd.mp he
        have hpos : 1 ≤ i := by rcases ho with ⟨t, ht⟩; omega
        have he_prev : Even (i - 1) := by rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
        have hst := (hstep (i - 1) (by omega)).1 he_prev
        rw [show i - 1 + 1 = i by omega] at hst
        have h1 := partner_symm hM' hpa
        have h2 := (partner_eq_some_iff hM').mpr hst.symm
        rw [h1] at h2; exact hna (i - 1) (by omega) (Option.some.inj h2.symm)
  have hg_sym : ∀ a b, g a = some b → g b = some a := by
    intro a b hab; simp only [g] at hab ⊢
    split_ifs at hab with h h0 ho
    · cases Option.some.inj hab
      have hi := h.choose_spec
      have hlt : h.choose < L := by
        by_contra hge; have : h.choose = L := by omega
        rw [this] at ho; exact (Nat.not_odd_iff_even.mpr hLeven) ho
      have hb : ∃ j, j ≤ L ∧ v j = v (h.choose + 1) := ⟨h.choose + 1, by omega, rfl⟩
      rw [dif_pos hb]
      have hjeq : hb.choose = h.choose + 1 :=
        hvinj _ _ hb.choose_spec.1 (by omega) hb.choose_spec.2
      have hne0 : hb.choose ≠ 0 := by omega
      have hno : ¬ Odd hb.choose := by rw [hjeq]; exact Nat.odd_add_one.not.mpr (by simpa using ho)
      rw [if_neg hne0, if_neg hno, hjeq, Nat.add_sub_cancel, hi.2]
    · cases Option.some.inj hab
      have hi := h.choose_spec
      have he : Even h.choose := Nat.not_odd_iff_even.mp ho
      have hpos : 2 ≤ h.choose := by rcases he with ⟨t, ht⟩; omega
      have hb : ∃ j, j ≤ L ∧ v j = v (h.choose - 1) := ⟨h.choose - 1, by omega, rfl⟩
      rw [dif_pos hb]
      have hjeq : hb.choose = h.choose - 1 :=
        hvinj _ _ hb.choose_spec.1 (by omega) hb.choose_spec.2
      have hne0 : hb.choose ≠ 0 := by omega
      have hjo : Odd hb.choose := by rw [hjeq]; rcases he with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
      rw [if_neg hne0, if_pos hjo, hjeq, show h.choose - 1 + 1 = h.choose by omega, hi.2]
    · have hna : ∀ i, i ≤ L → v i ≠ a := fun i hi heq => h ⟨i, hi, heq⟩
      have hnb := hmem_other hna hab
      rw [dif_neg (fun ⟨i, hi, heq⟩ => hnb i hi heq)]
      exact partner_symm hM' hab
  let M'' := matchingOfInv G g hg_adj hg_sym
  have hM'' : M''.IsMatching := matchingOfInv_isMatching G g hg_adj hg_sym
  have hv0_not : v 0 ∉ M''.verts := by
    simp only [M'', matchingOfInv, Set.mem_setOf_eq, g]
    have hx : ∃ i, i ≤ L ∧ v i = v 0 := ⟨0, Nat.zero_le L, rfl⟩
    rw [dif_pos hx]
    have : hx.choose = 0 := hvinj _ _ hx.choose_spec.1 (Nat.zero_le L) hx.choose_spec.2
    simp [this]
  have hvL_in : v L ∈ M''.verts := by
    simp only [M'', matchingOfInv, Set.mem_setOf_eq, g]
    have hx : ∃ i, i ≤ L ∧ v i = v L := ⟨L, le_rfl, rfl⟩
    rw [dif_pos hx]
    have heq : hx.choose = L := hvinj _ _ hx.choose_spec.1 le_rfl hx.choose_spec.2
    rw [heq]; have hne0 : L ≠ 0 := by omega
    simp [hne0, Nat.not_odd_iff_even.mpr hLeven]
  have hverts_eq : M''.verts = (M'.verts \ {v 0}) ∪ {v L} := by
    ext x; simp only [M'', matchingOfInv, Set.mem_setOf_eq, Set.mem_union, Set.mem_diff,
      Set.mem_singleton_iff, g]
    by_cases hx : ∃ i, i ≤ L ∧ v i = x
    · rw [dif_pos hx]
      obtain ⟨hi, hix⟩ := hx.choose_spec
      by_cases hi0 : hx.choose = 0
      · have hx0 : x = v 0 := by rw [← hix, hi0]
        subst hx0
        have hne : v 0 ≠ v L := fun h => by have := hvinj 0 L (Nat.zero_le L) le_rfl h; omega
        simp [hi0, hne]
      · simp only [hi0, ↓reduceIte]
        have hsome : (if Odd hx.choose then some (v (hx.choose + 1)) else some (v (hx.choose - 1))).isSome = true := by
          split_ifs <;> rfl
        simp only [hsome, true_iff]
        by_cases hiL : hx.choose = L
        · right; rw [← hix, hiL]
        · left
          have hne0 : x ≠ v 0 := fun h => hi0 (hvinj _ _ hi (Nat.zero_le L) (hix.trans h))
          refine ⟨?_, hne0⟩
          by_cases he : Even hx.choose
          · exact hix ▸ M'.edge_vert ((hstep hx.choose (by omega)).1 he)
          · have ho : Odd hx.choose := Nat.not_even_iff_odd.mp he
            have he_prev : Even (hx.choose - 1) := by rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
            have hst := (hstep (hx.choose - 1) (by omega)).1 he_prev
            rw [show hx.choose - 1 + 1 = hx.choose by omega] at hst
            exact hix ▸ M'.edge_vert hst.symm
    · rw [dif_neg hx, partner_isSome_iff hM']
      constructor
      · intro hm; left; exact ⟨hm, fun h => hx ⟨0, Nat.zero_le L, h.symm⟩⟩
      · rintro (⟨hm, _⟩ | rfl)
        · exact hm
        · exact (hx ⟨L, le_rfl, rfl⟩).elim
  have hv0_inM' : v 0 ∈ M'.verts := M'.edge_vert ((hstep 0 (by omega)).1 Even.zero)
  have hvc : M''.verts.ncard = M'.verts.ncard := by
    have hnot : v L ∉ M'.verts \ {v 0} := fun h => hL_notM' h.1
    rw [hverts_eq, Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hnot), Set.ncard_singleton,
      Set.ncard_diff_singleton_of_mem hv0_inM']
    have hpos : 1 ≤ M'.verts.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v 0, hv0_inM'⟩
    omega
  have hcard : M''.edgeSet.ncard = M'.edgeSet.ncard := by
    have := two_mul_matching_edgeCard M' hM'
    have := two_mul_matching_edgeCard M'' hM''
    omega
  refine ⟨M'', hM'', hcard, hv0_not, ?_⟩
  intro x hx hne hxin
  rw [hverts_eq] at hxin
  rcases hxin with ⟨hm, _⟩ | rfl
  · exact hx hm
  · exact hne rfl

/-- Two alternating trails ending at the same vertex `w` (`M`-matched, `M'`-unmatched)
must have the same starting vertex `u`! -/
private lemma alt_trail_end_inj {V : Type} [Fintype V] {G : SimpleGraph V}
    (M M' : G.Subgraph) (hM : M.IsMatching) (hM' : M'.IsMatching)
    {L1 L2 : ℕ} {v1 v2 : ℕ → V}
    (h1e : Even L1) (h2e : Even L2)
    (h1s : ∀ i, i < L1 → (Even i → M'.Adj (v1 i) (v1 (i + 1))) ∧ (Odd i → M.Adj (v1 i) (v1 (i + 1))))
    (h2s : ∀ i, i < L2 → (Even i → M'.Adj (v2 i) (v2 (i + 1))) ∧ (Odd i → M.Adj (v2 i) (v2 (i + 1))))
    (h10 : v1 0 ∉ M.verts) (h20 : v2 0 ∉ M.verts)
    (hend : v1 L1 = v2 L2) : v1 0 = v2 0 := by
  have hback : ∀ d, d ≤ L1 → d ≤ L2 → v1 (L1 - d) = v2 (L2 - d) := by
    intro d
    induction d with
    | zero => intro _ _; simpa using hend
    | succ d ih =>
      intro hd1 hd2
      have hprev := ih (by omega) (by omega)
      by_cases he : Even d
      · have h1o : Odd (L1 - (d + 1)) := by
          rcases h1e with ⟨a, ha⟩; rcases he with ⟨b, hb⟩; exact ⟨a - b - 1, by omega⟩
        have h2o : Odd (L2 - (d + 1)) := by
          rcases h2e with ⟨a, ha⟩; rcases he with ⟨b, hb⟩; exact ⟨a - b - 1, by omega⟩
        have ha1 := (h1s (L1 - (d + 1)) (by omega)).2 h1o
        have ha2 := (h2s (L2 - (d + 1)) (by omega)).2 h2o
        rw [show L1 - (d + 1) + 1 = L1 - d by omega] at ha1
        rw [show L2 - (d + 1) + 1 = L2 - d by omega] at ha2
        rw [hprev] at ha1
        have hp1 := (partner_eq_some_iff hM).mpr ha1.symm
        have hp2 := (partner_eq_some_iff hM).mpr ha2.symm
        rw [hp1] at hp2; exact Option.some.inj hp2
      · have ho : Odd d := Nat.not_even_iff_odd.mp he
        have h1ev : Even (L1 - (d + 1)) := by
          rcases h1e with ⟨a, ha⟩; rcases ho with ⟨b, hb⟩; exact ⟨a - b - 1, by omega⟩
        have h2ev : Even (L2 - (d + 1)) := by
          rcases h2e with ⟨a, ha⟩; rcases ho with ⟨b, hb⟩; exact ⟨a - b - 1, by omega⟩
        have ha1 := (h1s (L1 - (d + 1)) (by omega)).1 h1ev
        have ha2 := (h2s (L2 - (d + 1)) (by omega)).1 h2ev
        rw [show L1 - (d + 1) + 1 = L1 - d by omega] at ha1
        rw [show L2 - (d + 1) + 1 = L2 - d by omega] at ha2
        rw [hprev] at ha1
        have hp1 := (partner_eq_some_iff hM').mpr ha1.symm
        have hp2 := (partner_eq_some_iff hM').mpr ha2.symm
        rw [hp1] at hp2; exact Option.some.inj hp2
  by_cases hcmp : L1 = L2
  · have h := hback L1 le_rfl (by omega); simpa [hcmp] using h
  · rcases lt_or_gt_of_ne hcmp with hlt | hgt
    · have h := hback L1 le_rfl (by omega)
      rw [Nat.sub_self] at h
      have hpos : 1 ≤ L2 - L1 := by omega
      have h1o : Odd (L2 - L1 - 1) := by
        rcases h1e with ⟨a, ha⟩; rcases h2e with ⟨b, hb⟩; exact ⟨b - a - 1, by omega⟩
      have ha := (h2s (L2 - L1 - 1) (by omega)).2 h1o
      rw [show L2 - L1 - 1 + 1 = L2 - L1 by omega, ← h] at ha
      exact (h10 (M.edge_vert ha.symm)).elim
    · have h := hback L2 (by omega) le_rfl
      rw [Nat.sub_self] at h
      have hpos : 1 ≤ L1 - L2 := by omega
      have h1o : Odd (L1 - L2 - 1) := by
        rcases h1e with ⟨a, ha⟩; rcases h2e with ⟨b, hb⟩; exact ⟨a - b - 1, by omega⟩
      have ha := (h1s (L1 - L2 - 1) (by omega)).2 h1o
      rw [show L1 - L2 - 1 + 1 = L1 - L2 by omega, h] at ha
      exact (h20 (M.edge_vert ha.symm)).elim

/-- **Gallai's Lemma**: if `G` is a finite connected nonempty graph such that every vertex `x`
is missed by some maximum matching of `G`, then `G` is factor-critical. -/
private theorem gallai_lemma {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected)
    (hdel : ∀ x : V, ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = matchNum G ∧ x ∉ M.verts) :
    IsFactorCritical G := by
  have hno_two : ∀ (M : G.Subgraph), M.IsMatching → M.edgeSet.ncard = matchNum G →
      ∀ u v : V, u ≠ v → u ∉ M.verts → v ∉ M.verts → False := by
    let P : ℕ → Prop := fun k => ∃ (M : G.Subgraph) (u v : V) (w : G.Walk u v),
      M.IsMatching ∧ M.edgeSet.ncard = matchNum G ∧ u ≠ v ∧ u ∉ M.verts ∧ v ∉ M.verts ∧ w.length = k
    intro M0 hM0 hc0 u0 v0 hne0 hu0 hv0
    obtain ⟨w0⟩ := hconn u0 v0
    have hex : ∃ k, P k := ⟨w0.length, M0, u0, v0, w0, hM0, hc0, hne0, hu0, hv0, rfl⟩
    let k := Nat.find hex
    obtain ⟨M, u, v, w, hM, hc, hne, hu, hv, hwlen⟩ := Nat.find_spec hex
    cases w with
    | nil => exact hne rfl
    | @cons _ x _ hux w' =>
      cases w' with
      | nil =>
        obtain ⟨M', hM', hc'⟩ := matching_edge_insert hM hux hu hv
        have := matching_card_le_matchNum hM'
        omega
      | @cons _ y _ hxy w'' =>
        have hlen_lt : (SimpleGraph.Walk.cons hxy w'').length < k := by
          change (SimpleGraph.Walk.cons hxy w'').length < Nat.find hex
          have := hwlen; simp only [SimpleGraph.Walk.length_cons] at this ⊢; omega
        have hxv_ne : x ≠ v := by
          intro h; subst h
          have : ∃ M1 : G.Subgraph, M1.IsMatching ∧ M1.edgeSet.ncard = M.edgeSet.ncard + 1 :=
            matching_edge_insert hM hux hu hv
          obtain ⟨M1, hM1, hc1⟩ := this
          have := matching_card_le_matchNum hM1; omega
        obtain ⟨M', hM', hc', hx'⟩ := hdel x
        by_cases hu' : u ∈ M'.verts
        · by_cases hv' : v ∈ M'.verts
          · -- Both u and v are in M'.verts and not in M.verts
            obtain ⟨Lu, pu, hpu0, hLue, hLuge2, hpuinj, hpus, hpuLinM, hpuLnotM'⟩ :=
              alt_trail_spec M M' hM hM' hc hc' hu hu'
            have hpuL_eq : pu Lu = x := by
              by_contra hne_x
              obtain ⟨M'', hM'', hc'', hu'', hkeep⟩ :=
                alt_trail_swap M M' hM hM' hLue hLuge2 hpuinj hpus (hpu0 ▸ hu) hpuLnotM'
              have hx'' : x ∉ M''.verts := hkeep x hx' (Ne.symm hne_x)
              obtain ⟨M1, hM1, hc1⟩ := matching_edge_insert hM'' hux (hpu0 ▸ hu'') hx''
              have := matching_card_le_matchNum hM1; omega
            obtain ⟨Lv, pv, hpv0, hLve, hLvge2, hpvinj, hpvs, hpvLinM, hpvLnotM'⟩ :=
              alt_trail_spec M M' hM hM' hc hc' hv hv'
            have hpvL_ne_x : pv Lv ≠ x := by
              intro h; have heq := alt_trail_end_inj M M' hM hM' hLue hLve hpus hpvs
                (hpu0 ▸ hu) (hpv0 ▸ hv) (hpuL_eq.trans h.symm)
              rw [hpu0, hpv0] at heq; exact hne heq
            obtain ⟨M'', hM'', hc'', hv'', hkeep⟩ :=
              alt_trail_swap M M' hM hM' hLve hLvge2 hpvinj hpvs (hpv0 ▸ hv) hpvLnotM'
            have hx'' : x ∉ M''.verts := hkeep x hx' (Ne.symm hpvL_ne_x)
            exact Nat.find_min hex hlen_lt
              ⟨M'', x, v, SimpleGraph.Walk.cons hxy w'', hM'', hc''.trans hc', hxv_ne, hx'', hpv0 ▸ hv'', rfl⟩
          · exact Nat.find_min hex hlen_lt
              ⟨M', x, v, SimpleGraph.Walk.cons hxy w'', hM', hc', hxv_ne, hx', hv', rfl⟩
        · obtain ⟨M1, hM1, hc1⟩ := matching_edge_insert hM' hux hu' hx'
          have := matching_card_le_matchNum hM1; omega
  intro x
  obtain ⟨M, hM, hc, hx⟩ := hdel x
  refine ⟨M, hM, ?_⟩
  ext y; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · intro hy heq; subst heq; exact hx hy
  · intro hne
    by_contra hy
    exact hno_two M hM hc y x hne hy hx

/-! ## Section 3: Shortest odd cycle, Lemma 3.1, and Corollary 2.5 -/

/-- A closed walk of odd length in `G` yields a simple odd cycle minimizing `s` (`len = 2s+1`). -/
private lemma exists_shortest_odd_cycle {V : Type} [Fintype V] {G : SimpleGraph V}
    (hnb : ¬ ∃ col : V → Bool, ∀ u v : V, G.Adj u v → col u ≠ col v) :
    ∃ (s : ℕ) (c : Fin (2 * s + 1) → V),
      1 ≤ s ∧
      Function.Injective c ∧
      (∀ i : Fin (2 * s + 1), G.Adj (c i) (c (i + 1))) ∧
      (∀ (t : ℕ) (w : Fin (2 * t + 1) → V),
        (∀ i : Fin (2 * t + 1), G.Adj (w i) (w (i + 1))) → s ≤ t) := by
  have hex_walk : ∃ (k : ℕ) (w : Fin (2 * k + 1) → V),
      ∀ i : Fin (2 * k + 1), G.Adj (w i) (w (i + 1)) := by
    by_contra hno; push Not at hno
    apply hnb
    -- 2-color each connected component by parity of walk length from a base vertex!
    have hno_odd : ∀ (u : V) (p : G.Walk u u), Even p.length := by
      intro u p
      by_contra hodd
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
      let w : Fin (2 * k + 1) → V := fun i => p.getVert i.1
      obtain ⟨i, hi⟩ := hno k w
      apply hi
      have hlen : p.length = 2 * k + 1 := hk
      have hnext : (i + 1 : Fin (2 * k + 1)).1 = if i.1 + 1 < 2 * k + 1 then i.1 + 1 else 0 := by
        simp only [Fin.val_add, Fin.val_one]
        by_cases hlt : i.1 + 1 < 2 * k + 1
        · simp [hlt, Nat.mod_eq_of_lt hlt]
        · have heq : i.1 + 1 = 2 * k + 1 := by omega
          simp [hlt, heq]
      dsimp only [w]
      rw [hnext]
      split_ifs with hlt
      · exact p.adj_getVert_succ (by omega)
      · have heq : i.1 + 1 = p.length := by omega
        have h := p.adj_getVert_succ (i := i.1) (by omega)
        rw [heq, SimpleGraph.Walk.getVert_length] at h
        simpa only [SimpleGraph.Walk.getVert_zero] using h
    -- Define coloring: pick a representative r in each connected component
    let rep : G.ConnectedComponent → V := fun C => C.out
    have hrep : ∀ v, G.Reachable (rep (G.connectedComponentMk v)) v :=
      fun v => SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).out_eq
    let col : V → Bool := fun v => decide (Even (hrep v).some.length)
    refine ⟨col, ?_⟩
    intro u v huv
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound huv.reachable
    have hrv : G.Reachable (rep (G.connectedComponentMk u)) v := hcomp ▸ hrep v
    have hcol_v : col v = decide (Even hrv.some.length) := by
      have haux : ∀ (C1 C2 : G.ConnectedComponent) (h1 : G.Reachable (rep C1) v)
          (h2 : G.Reachable (rep C2) v), C1 = C2 → (Even h1.some.length ↔ Even h2.some.length) := by
        rintro C _ h1 h2 rfl; exact Iff.rfl
      dsimp only [col]
      exact decide_eq_decide.mpr (haux _ _ (hrep v) hrv hcomp.symm)
    have hev := hno_odd _ (((hrep u).some.concat huv).append hrv.some.reverse)
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse] at hev
    simp only [col, hcol_v]
    intro heq
    have hiff : Even (hrep u).some.length ↔ Even hrv.some.length := by
      have := congrArg (· = true) heq; simpa using this
    rw [Nat.even_add, Nat.even_add_one] at hev
    tauto
  let s := Nat.find hex_walk
  obtain ⟨c, hc_adj⟩ := Nat.find_spec hex_walk
  have hmin : ∀ (t : ℕ) (w : Fin (2 * t + 1) → V),
      (∀ i : Fin (2 * t + 1), G.Adj (w i) (w (i + 1))) → s ≤ t :=
    fun t w hw => Nat.find_min' hex_walk ⟨w, hw⟩
  have hs_pos : 1 ≤ s := by
    by_contra h0; push Not at h0
    have hns : Nat.find hex_walk = 0 := by omega
    let z : Fin (2 * Nat.find hex_walk + 1) := ⟨0, by omega⟩
    have hc0 := hc_adj z
    have hz : z + 1 = z := by
      ext; simp [Fin.val_add, z, hns]
    rw [hz] at hc0
    exact G.loopless.irrefl (c z) hc0
  have hsub : ∀ (p q : Fin (2 * s + 1)) (len : ℕ), Odd len → len < 2 * s + 1 →
      (p.1 + len) % (2 * s + 1) = q.1 → c p = c q → False := by
    intro p q len ⟨t, ht⟩ hlt hpq hcpq
    have ht_lt : t < s := by omega
    by_cases ht0 : t = 0
    · have h1len : len = 1 := by omega
      have hpq1 : p + 1 = q := by
        apply Fin.ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * s + 1 by omega)]
        rw [h1len] at hpq; exact hpq
      have hadj := hc_adj p
      rw [hpq1, ← hcpq] at hadj
      exact G.loopless.irrefl (c p) hadj
    · let w : Fin (2 * t + 1) → V := fun m => c ⟨(p.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
      have hw : ∀ m : Fin (2 * t + 1), G.Adj (w m) (w (m + 1)) := by
        intro m
        have h1 := hc_adj ⟨(p.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
        have h1val : (1 : Fin (2 * s + 1)).1 = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        have h1t : (1 : Fin (2 * t + 1)).1 = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        by_cases hm : m.1 + 1 < 2 * t + 1
        · have hnext : (m + 1 : Fin (2 * t + 1)).1 = m.1 + 1 := by
            rw [Fin.val_add, h1t, Nat.mod_eq_of_lt hm]
          have hidx : (⟨(p.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s + 1)) + 1 =
              ⟨(p.1 + (m + 1).1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ := by
            ext; rw [Fin.val_add, h1val, hnext]; dsimp only
            rw [Nat.mod_add_mod, Nat.add_assoc]
          dsimp only [w]; rw [← hidx]; exact h1
        · have hml : m.1 = 2 * t := by omega
          have hnext : (m + 1 : Fin (2 * t + 1)).1 = 0 := by
            rw [Fin.val_add, h1t, hml, Nat.mod_self]
          have hmod : (⟨(p.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s + 1)) + 1 = q := by
            apply Fin.ext; rw [Fin.val_add, h1val]; dsimp only
            rw [Nat.mod_add_mod, Nat.add_assoc, show m.1 + 1 = len by omega, hpq]
          have hq : (⟨(p.1 + (m + 1).1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s + 1)) = p := by
            ext; simp only [hnext, add_zero]; exact Nat.mod_eq_of_lt p.2
          change G.Adj (c ⟨(p.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩)
            (c ⟨(p.1 + (m + 1).1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩)
          rw [hq, hcpq, ← hmod]; exact h1
      exact absurd (hmin t w hw) (by omega)
  have hcinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · let a := j.1 - i.1
      let b := (2 * s + 1) - a
      by_cases ha : Odd a
      · exact hsub i j a ha (by omega)
          (by rw [show i.1 + a = j.1 by omega, Nat.mod_eq_of_lt j.2]) hij
      · have hb : Odd b := by
          have : Odd (a + b) := ⟨s, by omega⟩
          exact Nat.not_even_iff_odd.mp ((Nat.odd_add.mp this).not.mp ha)
        exact hsub j i b hb (by omega)
          (by rw [show j.1 + b = i.1 + (2 * s + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]) hij.symm
    · let a := i.1 - j.1
      let b := (2 * s + 1) - a
      by_cases ha : Odd a
      · exact hsub j i a ha (by omega)
          (by rw [show j.1 + a = i.1 by omega, Nat.mod_eq_of_lt i.2]) hij.symm
      · have hb : Odd b := by
          have : Odd (a + b) := ⟨s, by omega⟩
          exact Nat.not_even_iff_odd.mp ((Nat.odd_add.mp this).not.mp ha)
        exact hsub i j b hb (by omega)
          (by rw [show i.1 + b = j.1 + (2 * s + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]) hij
  exact ⟨s, c, hs_pos, hcinj, hc_adj, hmin⟩

/-- Helper: build an odd closed walk from `v` through arc `c i, c (i+1), ..., c j` of odd length `a`. -/
private lemma arc_odd_walk {V : Type} {G : SimpleGraph V} {s : ℕ}
    {c : Fin (2 * s + 1) → V} (hc : ∀ i, G.Adj (c i) (c (i + 1)))
    {v : V} {i : Fin (2 * s + 1)} {a : ℕ} (ha_odd : Odd a) (ha_pos : 1 ≤ a)
    (hv1 : G.Adj v (c i)) (hv2 : G.Adj (c ⟨(i.1 + a) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩) v) :
    ∃ (t : ℕ) (w : Fin (2 * t + 1) → V), 2 * t + 1 = a + 2 ∧
      ∀ m : Fin (2 * t + 1), G.Adj (w m) (w (m + 1)) := by
  obtain ⟨u, hu⟩ := ha_odd
  have h1u : (1 : Fin (2 * (u + 1) + 1)).1 = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (show 1 < 2 * (u + 1) + 1 by omega)
  refine ⟨u + 1, fun m => if m.1 = 0 then v else c ⟨(i.1 + (m.1 - 1)) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩,
    by omega, ?_⟩
  intro m
  by_cases hm0 : m.1 = 0
  · have hm1 : (m + 1 : Fin (2 * (u + 1) + 1)).1 = 1 := by
      rw [Fin.val_add, h1u, hm0, zero_add, Nat.mod_eq_of_lt (by omega)]
    simp only [hm0, ↓reduceIte, hm1, one_ne_zero, Nat.sub_self, add_zero, Nat.mod_eq_of_lt i.2]
    exact hv1
  · by_cases hml : m.1 = a + 1
    · have hm1 : (m + 1 : Fin (2 * (u + 1) + 1)).1 = 0 := by
        rw [Fin.val_add, h1u, hml, show a + 1 + 1 = 2 * (u + 1) + 1 by omega, Nat.mod_self]
      simp only [hm0, ↓reduceIte, hm1, show m.1 - 1 = a by omega]
      exact hv2
    · have hm_lt : m.1 + 1 < 2 * (u + 1) + 1 := by omega
      have hm1 : (m + 1 : Fin (2 * (u + 1) + 1)).1 = m.1 + 1 := by
        rw [Fin.val_add, h1u, Nat.mod_eq_of_lt hm_lt]
      simp only [hm0, ↓reduceIte, hm1, show m.1 + 1 ≠ 0 by omega]
      by_cases hs0 : s = 0
      · have h0 : ∀ x : Fin (2 * s + 1), x = i := fun x => Fin.ext (by omega)
        have h1 := hc i
        have hi1 : i + 1 = i := h0 (i + 1)
        rw [hi1] at h1
        have ha1 : (⟨(i.1 + (m.1 - 1)) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s + 1)) = i := h0 _
        have ha2 : (⟨(i.1 + (m.1 + 1 - 1)) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s + 1)) = i := h0 _
        rw [ha1, ha2]; exact h1
      · have h1s : (1 : Fin (2 * s + 1)).1 = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (show 1 < 2 * s + 1 by omega)
        have h1 := hc ⟨(i.1 + (m.1 - 1)) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
        have hadd : (⟨(i.1 + (m.1 - 1)) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s + 1)) + 1 =
            ⟨(i.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ := by
          ext; rw [Fin.val_add, h1s]; dsimp only
          rw [Nat.mod_add_mod, show i.1 + (m.1 - 1) + 1 = i.1 + m.1 by omega]
        rw [hadd] at h1
        simpa only [show m.1 + 1 - 1 = m.1 by omega] using h1

private lemma tf_no_adj_pair {V : Type} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b) : False := by
  have h1 : v ≠ a := hva.ne
  have h2 : a ≠ b := hab.ne
  have h3 : v ≠ b := hvb.ne
  apply hcf {v, a, b}
  refine ⟨?_, Finset.card_eq_three.mpr ⟨v, a, b, h1, h3, h2, rfl⟩⟩
  intro x hx y hy hne
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | exact hva | exact hva.symm | exact hvb | exact hvb.symm | exact hab | exact hab.symm

/-- In a triangle-free graph, any vertex has at most `s` neighbors on any `(2s+1)`-cycle. -/
private lemma tf_cycle_nbrs_le {V : Type} [Fintype V] {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {s : ℕ} {c : Fin (2 * s + 1) → V} (hc : ∀ i, G.Adj (c i) (c (i + 1))) (v : V) :
    (Finset.univ.filter fun i : Fin (2 * s + 1) => G.Adj v (c i)).card ≤ s := by
  let S := Finset.univ.filter fun i : Fin (2 * s + 1) => G.Adj v (c i)
  let T := S.image (· + 1)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro j hjS hjT
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hjT
    exact tf_no_adj_pair hcf (Finset.mem_filter.mp hiS).2 (Finset.mem_filter.mp hjS).2 (hc i)
  have hcard : S.card + T.card ≤ 2 * s + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc (S ∪ T).card ≤ (Finset.univ : Finset (Fin (2 * s + 1))).card := Finset.card_le_univ _
      _ = 2 * s + 1 := by simp
  have hTeq : T.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h => by simpa using h)
  change S.card ≤ s; omega

/-- On a shortest odd cycle `C_{2s+1}` (`s ≥ 2`) in a triangle-free graph:
every vertex `c i` has exactly 2 neighbors on `C`, and every vertex outside `C` has ≤ 2 neighbors on `C`. -/
private lemma shortest_odd_cycle_nbrs_le_two {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {s : ℕ} (hs : 2 ≤ s)
    {c : Fin (2 * s + 1) → V} (hcinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (i + 1)))
    (hmin : ∀ (t : ℕ) (w : Fin (2 * t + 1) → V),
      (∀ i : Fin (2 * t + 1), G.Adj (w i) (w (i + 1))) → s ≤ t)
    (v : V) :
    (Finset.univ.filter fun i : Fin (2 * s + 1) => G.Adj v (c i)).card ≤ 2 := by
  by_cases hs2 : s = 2
  · have := tf_cycle_nbrs_le hcf hc v; omega
  · have hs3 : 3 ≤ s := by omega
    by_contra hgt; push Not at hgt
    let S := Finset.univ.filter fun i : Fin (2 * s + 1) => G.Adj v (c i)
    have hS3 : 3 ≤ S.card := hgt
    -- Extract 3 distinct elements sorted by Fin.val: i < j < k
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS3
    let L := T.sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort, hTcard]
    let i := L[0]'(by omega)
    let j := L[1]'(by omega)
    let k := L[2]'(by omega)
    have hsorted : L.Pairwise (· < ·) := by
      have hp := T.pairwise_sort (· ≤ ·)
      have hn := T.sort_nodup (· ≤ ·)
      exact (hp.and hn).imp fun h => lt_of_le_of_ne h.1 h.2
    have hij : i.1 < j.1 := List.pairwise_iff_getElem.mp hsorted 0 1 (by omega) (by omega) (by omega)
    have hjk : j.1 < k.1 := List.pairwise_iff_getElem.mp hsorted 1 2 (by omega) (by omega) (by omega)
    have hvi : G.Adj v (c i) := (Finset.mem_filter.mp (hTS ((Finset.mem_sort _).mp (List.getElem_mem _)))).2
    have hvj : G.Adj v (c j) := (Finset.mem_filter.mp (hTS ((Finset.mem_sort _).mp (List.getElem_mem _)))).2
    have hvk : G.Adj v (c k) := (Finset.mem_filter.mp (hTS ((Finset.mem_sort _).mp (List.getElem_mem _)))).2
    let a := j.1 - i.1
    let b := k.1 - j.1
    let r := (2 * s + 1) - (k.1 - i.1)
    have habr : a + b + r = 2 * s + 1 := by omega
    have hna : a ≠ 1 := by
      intro ha1
      have hji : j = i + 1 := by ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * s + 1 by omega), Nat.mod_eq_of_lt (show i.1 + 1 < 2 * s + 1 by omega)]; omega
      exact tf_no_adj_pair hcf hvi hvj (hji ▸ hc i)
    have hnb : b ≠ 1 := by
      intro hb1
      have hkj : k = j + 1 := by ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * s + 1 by omega), Nat.mod_eq_of_lt (show j.1 + 1 < 2 * s + 1 by omega)]; omega
      exact tf_no_adj_pair hcf hvj hvk (hkj ▸ hc j)
    have hnr : r ≠ 1 := by
      intro hr1
      have hik : i = k + 1 := by
        ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * s + 1 by omega), show k.1 + 1 = 2 * s + 1 by omega, Nat.mod_self]; omega
      exact tf_no_adj_pair hcf hvk hvi (hik ▸ hc k)
    have h2 : a ≥ 2 ∧ b ≥ 2 ∧ r ≥ 2 := by omega
    -- Case split on whether v ∈ range c: if v = c m, handle chord directly!
    -- Even better: arc_odd_walk ALSO works when v = c m since it only needs G.Adj v (c i), G.Adj (c j) v,
    -- and gives a closed odd walk of length a + 2 < 2s + 1 (still contradicts hmin)!
    have hkill : ∀ (p : Fin (2 * s + 1)) (len : ℕ), Odd len → 2 ≤ len → len ≤ 2 * s - 3 →
        G.Adj v (c p) → G.Adj (c ⟨(p.1 + len) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩) v → False := by
      intro p len hodd hge hle hp1 hp2
      obtain ⟨t, w, hlen, hw⟩ := arc_odd_walk hc hodd (by omega) hp1 hp2
      exact absurd (hmin t w hw) (by omega)
    have hodd_one : Odd a ∨ Odd b ∨ Odd r := by
      by_contra hno; push Not at hno
      have hae : Even a := Nat.not_odd_iff_even.mp hno.1
      have hbe : Even b := Nat.not_odd_iff_even.mp hno.2.1
      have hre : Even r := Nat.not_odd_iff_even.mp hno.2.2
      rcases hae with ⟨x, hx⟩; rcases hbe with ⟨y, hy⟩; rcases hre with ⟨z, hz⟩; omega
    rcases hodd_one with ha | hb | hr
    · exact hkill i a ha h2.1 (by omega) hvi (by
        convert hvj.symm using 2; ext; simp [Nat.mod_eq_of_lt j.2, show i.1 + a = j.1 by omega])
    · exact hkill j b hb h2.2.1 (by omega) hvj (by
        convert hvk.symm using 2; ext; simp [Nat.mod_eq_of_lt k.2, show j.1 + b = k.1 by omega])
    · exact hkill k r hr h2.2.2 (by omega) hvk (by
        convert hvi.symm using 2; ext
        have : k.1 + r = i.1 + (2 * s + 1) := by omega
        simp [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])

/-- **Corollary 2.5** (Andrásfai–Erdős–Sós for triangles): every finite nonempty triangle-free
non-bipartite graph has a vertex of degree at most `2n / 5`. -/
private theorem andrasfai_erdos_sos_3 {V : Type} [Fintype V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    (hnb : ¬ ∃ col : V → Bool, ∀ u v : V, G.Adj u v → col u ≠ col v) :
    ∃ v : V, 5 * deg G v ≤ 2 * Fintype.card V := by
  obtain ⟨s, c, hs1, hcinj, hc, hmin⟩ := exists_shortest_odd_cycle hnb
  have hs2 : 2 ≤ s := by
    by_contra hlt; have : s = 1 := by omega
    subst this
    exact tf_no_adj_pair hcf (hc 0) (hc 2).symm (hc 1)
  have hsum_le : ∑ i : Fin (2 * s + 1), deg G (c i) ≤ 2 * Fintype.card V := by
    have hdc : ∑ i : Fin (2 * s + 1), deg G (c i) =
        ∑ v : V, (Finset.univ.filter fun i : Fin (2 * s + 1) => G.Adj v (c i)).card := by
      have hl : ∀ i : Fin (2 * s + 1), deg G (c i) =
          (Finset.univ.filter fun v : V => G.Adj v (c i)).card := by
        intro i; rw [deg_eq_degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
        congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact G.adj_comm _ _
      simp_rw [hl, Finset.card_filter]
      exact Finset.sum_comm
    rw [hdc]
    calc ∑ v : V, (Finset.univ.filter fun i : Fin (2 * s + 1) => G.Adj v (c i)).card
        ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ =>
          shortest_odd_cycle_nbrs_le_two hcf hs2 hcinj hc hmin v
      _ = 2 * Fintype.card V := by simp [mul_comm]
  by_contra hall; push Not at hall
  have hge : (2 * s + 1) * (2 * Fintype.card V + 1) ≤ 5 * ∑ i : Fin (2 * s + 1), deg G (c i) := by
    rw [Finset.mul_sum]
    calc (2 * s + 1) * (2 * Fintype.card V + 1)
        = ∑ _i : Fin (2 * s + 1), (2 * Fintype.card V + 1) := by simp
      _ ≤ ∑ i : Fin (2 * s + 1), 5 * deg G (c i) := Finset.sum_le_sum fun i _ => hall (c i)
  nlinarith

/-- A factor-critical graph on more than one vertex is not bipartite. -/
private lemma factor_critical_not_bipartite' {V : Type} [Fintype V]
    (hcard : 1 < Fintype.card V) {G : SimpleGraph V} (hfc : IsFactorCritical G) :
    ¬ ∃ col : V → Bool, ∀ u v : V, G.Adj u v → col u ≠ col v := by
  rintro ⟨col, hcol⟩
  let A := Finset.univ.filter fun v : V => col v = true
  let B := Finset.univ.filter fun v : V => col v = false
  have hmatch_eq : ∀ v : V, (col v = true → B.card = A.card - 1) ∧
      (col v = false → A.card = B.card - 1) := by
    intro v
    obtain ⟨M, hM, hv⟩ := hfc v
    have h1 : ∀ a ∈ A.erase v, ∃ b ∈ B.erase v, M.Adj a b := by
      intro a ha
      have ha' : a ∈ M.verts := by rw [hv]; exact (Finset.mem_erase.mp ha).1
      obtain ⟨b, hb, _⟩ := hM ha'
      refine ⟨b, Finset.mem_erase.mpr ⟨by have h := M.edge_vert hb.symm; rw [hv] at h; exact h, ?_⟩, hb⟩
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hc := hcol a b (M.adj_sub hb)
      have hca := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
      rw [hca] at hc; cases hb_c : col b <;> simp [hb_c] at hc ⊢
    have h2 : ∀ b ∈ B.erase v, ∃ a ∈ A.erase v, M.Adj a b := by
      intro b hb
      have hb' : b ∈ M.verts := by rw [hv]; exact (Finset.mem_erase.mp hb).1
      obtain ⟨a, ha, _⟩ := hM hb'
      refine ⟨a, Finset.mem_erase.mpr ⟨by have h := M.edge_vert ha.symm; rw [hv] at h; exact h, ?_⟩, ha.symm⟩
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hc := hcol b a (M.adj_sub ha)
      have hcb := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
      rw [hcb] at hc; cases ha_c : col a <;> simp [ha_c] at hc ⊢
    have hbij : (A.erase v).card = (B.erase v).card :=
      Finset.card_bij (fun a ha => (h1 a ha).choose)
        (fun a ha => (h1 a ha).choose_spec.1)
        (fun a1 ha1 a2 ha2 heq => by
          have hm1 := (h1 a1 ha1).choose_spec.2
          have hm2 := (h1 a2 ha2).choose_spec.2
          rw [← heq] at hm2
          exact (hM (M.edge_vert hm1.symm)).unique hm1.symm hm2.symm)
        (fun b hb => by
          obtain ⟨a, ha, hab⟩ := h2 b hb
          exact ⟨a, ha, (hM (M.edge_vert hab)).unique (h1 a ha).choose_spec.2 hab⟩)
    constructor
    · intro hcv
      have hA : (A.erase v).card = A.card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩)
      have hB : B.erase v = B :=
        Finset.erase_eq_of_notMem (by simp [B, hcv])
      rw [hA, hB] at hbij
      exact hbij.symm
    · intro hcv
      have hB : (B.erase v).card = B.card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩)
      have hA : A.erase v = A :=
        Finset.erase_eq_of_notMem (by simp [A, hcv])
      rw [hA, hB] at hbij
      exact hbij
  have hsum : A.card + B.card = Fintype.card V := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    rw [← Finset.card_union_of_disjoint hdisj]
    have : A ∪ B = Finset.univ := by ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]; cases col v <;> simp
    rw [this, Finset.card_univ]
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
      have h1 := (hmatch_eq a).1 (Finset.mem_filter.mp ha).2
      have h2 := (hmatch_eq b).2 (Finset.mem_filter.mp hb).2
      have := Finset.Nonempty.card_pos ⟨a, ha⟩
      have := Finset.Nonempty.card_pos ⟨b, hb⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      obtain ⟨a, ha⟩ := hA
      have h1 := (hmatch_eq a).1 (Finset.mem_filter.mp ha).2
      simp [hB] at h1 hsum; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    obtain ⟨b, hb⟩ : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hB; simp [hA, hB] at hsum; omega
    have h2 := (hmatch_eq b).2 (Finset.mem_filter.mp hb).2
    simp [hA] at h2 hsum; omega

/-- **Mantel's theorem** from Mathlib's Turán theorem (`r = 2`). -/
private lemma mantel_bound {V : Type} [Fintype V] {G : SimpleGraph V} (hcf : G.CliqueFree 3) :
    4 * G.edgeSet.ncard ≤ (Fintype.card V) ^ 2 := by
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hcf
  rw [edgeCard_eq_card_edgeFinset]
  dsimp only at h
  have hmod : Fintype.card V % 2 = 0 ∨ Fintype.card V % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hmod with hm | hm
  · simp [hm] at h; omega
  · simp [hm] at h; omega

/-- **Lemma 3.1**: every finite triangle-free factor-critical graph `H` satisfies
`|E(H)| ≤ 1 + ν(H)^2`. -/
private lemma factor_critical_tf_edges {V : Type} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) (hfc : IsFactorCritical G) :
    G.edgeSet.ncard ≤ 1 + (matchNum G) ^ 2 := by
  set h := matchNum G
  have hcard : Fintype.card V = 2 * h + 1 := card_of_isFactorCritical hfc
  by_cases hh0 : h = 0
  · rw [show h = 0 from hh0] at hcard ⊢
    have h1 : Fintype.card V = 1 := by omega
    have : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e he => by
      induction e using Sym2.ind with | _ a b =>
        have : a = b := Fintype.card_le_one_iff.mp (by omega) a b
        exact G.loopless.irrefl a (this ▸ he)
    simp [this]
  · have hgt1 : 1 < Fintype.card V := by omega
    have hnb := factor_critical_not_bipartite' hgt1 hfc
    obtain ⟨s, c, hs1, hcinj, hc, hmin⟩ := exists_shortest_odd_cycle hnb
    have hs2 : 2 ≤ s := by
      by_contra hlt; have : s = 1 := by omega
      subst this
      exact tf_no_adj_pair hcf (hc 0) (hc 2).symm (hc 1)
    let C : Finset V := Finset.univ.image c
    have hCcard : C.card = 2 * s + 1 := by rw [Finset.card_image_of_injective _ hcinj]; simp
    have hCsub : C.card ≤ Fintype.card V := Finset.card_le_univ C
    have hs_le_h : s ≤ h := by omega
    let R : Finset V := Finset.univ \ C
    have hRcard : R.card = 2 * h - 2 * s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hCcard]; omega
    -- Partition G.edgeFinset into edges with 0, 1, or 2 endpoints in C
    let eCC := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ C
    let eCR := G.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ C) ∧ (∃ w ∈ e, w ∉ C)
    let eRR := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∉ C
    have hpart : G.edgeFinset.card ≤ eCC.card + eCR.card + eRR.card := by
      calc G.edgeFinset.card ≤ (eCC ∪ eCR ∪ eRR).card := Finset.card_le_card fun e he => by
            induction e using Sym2.ind with | _ a b =>
              by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, by simp [ha, hb]⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, ⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, ⟨b, by simp, hb⟩, ⟨a, by simp, ha⟩⟩))
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by simp [ha, hb]⟩)
        _ ≤ (eCC ∪ eCR).card + eRR.card := Finset.card_union_le _ _
        _ ≤ eCC.card + eCR.card + eRR.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    -- Bound 1: eCC.card ≤ 2s + 1 (shortest odd cycle is chordless!)
    have hCC : eCC.card ≤ 2 * s + 1 := by
      have hsub : eCC ⊆ Finset.univ.image (fun i : Fin (2 * s + 1) => s(c i, c (i + 1))) := by
        intro e he
        induction e using Sym2.ind with | _ a b =>
          obtain ⟨heG, hmem⟩ := Finset.mem_filter.mp he
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hmem a (by simp))
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hmem b (by simp))
          have hadj : G.Adj (c i) (c j) := by simpa using heG
          have hne : i ≠ j := fun h => hadj.ne (by rw [h])
          -- Show j = i + 1 or i = j + 1 using hmin (chord splits C_{2s+1} into shorter odd cycle)
          have hconsec : j = i + 1 ∨ i = j + 1 := by
            have hkill_even : ∀ (p q : Fin (2 * s + 1)) (a : ℕ), G.Adj (c p) (c q) →
                Even a → 2 ≤ a → a ≤ 2 * s - 2 →
                (p.1 + a) % (2 * s + 1) = q.1 → False := by
              intro p q a hpq hae hge hle hmod
              obtain ⟨t, ht⟩ := hae
              have ht_lt : t < s := by omega
              let w : Fin (2 * t + 1) → V :=
                fun m => c ⟨(p.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
              have hw : ∀ m : Fin (2 * t + 1), G.Adj (w m) (w (m + 1)) := by
                intro m
                by_cases hm : m.1 < 2 * t
                · have h1 := hc ⟨(p.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
                  have hnext : (m + 1 : Fin (2 * t + 1)).1 = m.1 + 1 := by
                    simp [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (show m.1 + 1 < 2 * t + 1 by omega)]
                  have hadd : (⟨(p.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s + 1)) + 1 =
                      ⟨(p.1 + (m + 1).1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ := by
                    ext; rw [Fin.val_add, Fin.val_one', hnext]; dsimp only
                    rw [Nat.mod_eq_of_lt (show 1 < 2 * s + 1 by omega), Nat.mod_add_mod, Nat.add_assoc]
                  rwa [hadd] at h1
                · have hml : m.1 = 2 * t := by omega
                  have hnext : (m + 1 : Fin (2 * t + 1)).1 = 0 := by
                    simp [Fin.val_add, Fin.val_one, hml]
                  have hp0 : (⟨(p.1 + (m + 1).1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s + 1)) = p := by
                    ext; simp only [hnext, add_zero]; exact Nat.mod_eq_of_lt p.2
                  have hq : (⟨(p.1 + m.1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s + 1)) = q :=
                    Fin.ext (by dsimp only; rw [hml, show 2 * t = a by omega, hmod])
                  dsimp only [w]
                  rw [hp0, hq]; exact hpq.symm
              exact absurd (hmin t w hw) (by omega)
            by_contra hnc; push Not at hnc
            have hij_ne : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
            have hi_lt := i.2; have hj_lt := j.2
            let a1 := if i.1 < j.1 then j.1 - i.1 else (2 * s + 1) - (i.1 - j.1)
            let a2 := (2 * s + 1) - a1
            have ha1_pos : 1 ≤ a1 := by dsimp only [a1]; split_ifs <;> omega
            have ha1_lt : a1 < 2 * s + 1 := by dsimp only [a1]; split_ifs <;> omega
            have ha12 : a1 + a2 = 2 * s + 1 := by omega
            have h1s : (1 : Fin (2 * s + 1)).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
            have ha1_ge2 : 2 ≤ a1 := by
              by_contra hlt
              have h1eq : a1 = 1 := by omega
              apply hnc.1; apply Fin.ext; rw [Fin.val_add, h1s]
              dsimp only [a1] at h1eq; split_ifs at h1eq with hij
              · rw [Nat.mod_eq_of_lt (show i.1 + 1 < 2 * s + 1 by omega)]; omega
              · have hi_max : i.1 = 2 * s := by omega
                have hj0 : j.1 = 0 := by omega
                rw [hi_max, hj0, Nat.mod_self]
            have ha2_ge2 : 2 ≤ a2 := by
              by_contra hlt
              have h2eq : a2 = 1 := by omega
              apply hnc.2; apply Fin.ext; rw [Fin.val_add, h1s]
              dsimp only [a1, a2] at h2eq; split_ifs at h2eq with hij
              · have hj_max : j.1 = 2 * s := by omega
                have hi0 : i.1 = 0 := by omega
                rw [hj_max, hi0, Nat.mod_self]
              · rw [Nat.mod_eq_of_lt (show j.1 + 1 < 2 * s + 1 by omega)]; omega
            have hmod1 : (i.1 + a1) % (2 * s + 1) = j.1 := by
              dsimp only [a1]; split_ifs with hlt
              · rw [show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
              · rw [show i.1 + (2 * s + 1 - (i.1 - j.1)) = j.1 + (2 * s + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
            have hmod2 : (j.1 + a2) % (2 * s + 1) = i.1 := by
              dsimp only [a1, a2]; split_ifs with hlt
              · rw [show j.1 + (2 * s + 1 - (j.1 - i.1)) = i.1 + (2 * s + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
              · rw [show j.1 + (2 * s + 1 - (2 * s + 1 - (i.1 - j.1))) = i.1 by omega,
                  Nat.mod_eq_of_lt i.2]
            by_cases he1 : Even a1
            · exact hkill_even i j a1 hadj he1 ha1_ge2 (by rcases he1 with ⟨x, hx⟩; omega) hmod1
            · have he2 : Even a2 := by
                rcases Nat.not_even_iff_odd.mp he1 with ⟨x, hx⟩; exact ⟨s - x, by omega⟩
              exact hkill_even j i a2 hadj.symm he2 ha2_ge2 (by rcases he2 with ⟨x, hx⟩; omega) hmod2
          rcases hconsec with rfl | rfl
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Sym2.eq_swap⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    -- Wait: let's replace hconsec directly below!
    -- Bound 2: eCR.card ≤ (2h - 2s) * s
    have hCR : eCR.card ≤ (2 * h - 2 * s) * s := by
      have hsub : eCR ⊆ R.biUnion fun w =>
          (Finset.univ.filter fun i : Fin (2 * s + 1) => G.Adj w (c i)).image fun i => s(w, c i) := by
        intro e he
        induction e using Sym2.ind with | _ a b =>
          obtain ⟨heG, ⟨u, hu, huC⟩, ⟨w, hw, hwC⟩⟩ := Finset.mem_filter.mp he
          simp only [Sym2.mem_iff] at hu hw
          rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
          · exact (hwC huC).elim
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huC
            refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩, ?_⟩
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G.adj_comm] using heG⟩, Sym2.eq_swap⟩
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huC
            refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩, ?_⟩
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using heG⟩, rfl⟩
          · exact (hwC huC).elim
      calc eCR.card ≤ ∑ w ∈ R, ((Finset.univ.filter fun i : Fin (2 * s + 1) => G.Adj w (c i)).image
              fun i => s(w, c i)).card := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ ≤ ∑ w ∈ R, (Finset.univ.filter fun i : Fin (2 * s + 1) => G.Adj w (c i)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _w ∈ R, s := Finset.sum_le_sum fun w _ => tf_cycle_nbrs_le hcf hc w
        _ = R.card * s := by simp
        _ = (2 * h - 2 * s) * s := by rw [hRcard]
    -- Bound 3: eRR.card ≤ (h - s)^2 via Mantel on G.induce R
    have hRR : eRR.card ≤ (h - s) ^ 2 := by
      let HR : SimpleGraph {v : V // v ∈ R} := G.induce (R : Set V)
      have hHR_cf : HR.CliqueFree 3 := fun s hs => hcf (s.map ⟨Subtype.val, Subtype.val_injective⟩)
        ⟨fun x hx y hy hne => by
          obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
          exact hs.1 hx' hy' (fun he => hne (by rw [he])),
         by rw [Finset.card_map]; exact hs.2⟩
      have hmantel := mantel_bound hHR_cf
      have hcardR : Fintype.card {v : V // v ∈ R} = 2 * (h - s) := by
        rw [Fintype.card_coe, hRcard]; omega
      rw [hcardR] at hmantel
      have hmap : eRR.card ≤ HR.edgeSet.ncard := by
        rw [edgeCard_eq_card_edgeFinset]
        have hsub : eRR ⊆ HR.edgeFinset.image (Sym2.map Subtype.val) := by
          intro e he
          induction e using Sym2.ind with | _ a b =>
            obtain ⟨heG, hnot⟩ := Finset.mem_filter.mp he
            have ha : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot a (by simp)⟩
            have hb : b ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot b (by simp)⟩
            refine Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
            simpa [HR] using heG
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      nlinarith
    rw [edgeCard_eq_card_edgeFinset]
    rw [show 2 * h - 2 * s = 2 * (h - s) by omega] at hCR
    have hsum_eq : (h - s) + s = h := Nat.sub_add_cancel hs_le_h
    calc G.edgeFinset.card ≤ eCC.card + eCR.card + eRR.card := hpart
      _ ≤ (2 * s + 1) + 2 * (h - s) * s + (h - s) ^ 2 := by omega
      _ ≤ 1 + ((h - s) + s) ^ 2 := by nlinarith
      _ = 1 + h ^ 2 := by rw [hsum_eq]

/-! ## Section 4: Clean rewrite of `shortest_odd_cycle_chordless` (used above) -/
-- Note: we will patch hconsec in `factor_critical_tf_edges` right after checking!

/-! ## Section 5: Explicit extremal graphs `A_d`, `B_d`, `M_5` -/

/-- Generic `C_5` blow-up graph with part sizes `s : Fin 5 → ℕ` and forbidden edge predicates
`forb p i j` between part `p` and part `p + 1`. Automatically triangle-free! -/
private def c5Blow (s : Fin 5 → ℕ) (forb : Fin 5 → ℕ → ℕ → Prop) :
    SimpleGraph (Σ p : Fin 5, Fin (s p)) where
  Adj u v := (v.1 = u.1 + 1 ∧ ¬ forb u.1 u.2.1 v.2.1) ∨ (u.1 = v.1 + 1 ∧ ¬ forb v.1 v.2.1 u.2.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases u with ⟨p, i⟩; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (fin_cases p <;> simp at h1)⟩

private lemma c5Blow_cliqueFree (s : Fin 5 → ℕ) (forb : Fin 5 → ℕ → ℕ → Prop) :
    (c5Blow s forb).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.2
  have h1 := ht.1 (by simp) (by simp) hab
  have h2 := ht.1 (by simp) (by simp) hbc
  have h3 := ht.1 (by simp) (by simp) hac
  have h1' : b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 := by rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have h2' : c.1 = b.1 + 1 ∨ b.1 = c.1 + 1 := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have h3' : c.1 = a.1 + 1 ∨ a.1 = c.1 + 1 := by rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  generalize a.1 = pa, b.1 = pb, c.1 = pc at h1' h2' h3'
  fin_cases pa <;> fin_cases pb <;> fin_cases pc <;> simp_all

/-- Hall's theorem corollary: any balanced bipartite relation on `Fin m × Fin m` (`m ≥ 2`)
where every vertex on both sides has at most `1` non-neighbor admits a bijection matching. -/
private lemma bipartite_pm_miss_le_one {m : ℕ} (hm : 2 ≤ m) (R : Fin m → Fin m → Prop)
    (hL : ∀ i : Fin m, (Finset.univ.filter fun j : Fin m => ¬ R i j).card ≤ 1)
    (hR : ∀ j : Fin m, (Finset.univ.filter fun i : Fin m => ¬ R i j).card ≤ 1) :
    ∃ e : Fin m ≃ Fin m, ∀ i : Fin m, R i (e i) := by
  have hall : ∀ s : Finset (Fin m), s.card ≤ (Finset.univ.filter fun j : Fin m => ∃ i ∈ s, R i j).card := by
    intro s
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hs1 : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs1
        have hcomp : (Finset.univ.filter fun j : Fin m => R i j).card +
            (Finset.univ.filter fun j : Fin m => ¬ R i j).card = m := by
          simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j => R i j)
        have hne : (Finset.univ.filter fun j : Fin m => ∃ x ∈ ({i} : Finset _), R x j) =
            Finset.univ.filter fun j : Fin m => R i j := by ext j; simp
        rw [hne]; have := hL i; omega
      · -- |s| ≥ 2: every j ∈ Fin m has at least 1 neighbor in s!
        have huniv : (Finset.univ.filter fun j : Fin m => ∃ i ∈ s, R i j) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_contra hno; push Not at hno
          have hsub : s ⊆ Finset.univ.filter fun i : Fin m => ¬ R i j :=
            fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno i hi⟩
          have := Finset.card_le_card hsub; have := hR j; omega
        rw [huniv, Finset.card_univ, Fintype.card_fin]
        exact Finset.card_le_univ s |>.trans (by simp)
  obtain ⟨f, hfinj, hfR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp (by
    intro s; convert hall s)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hfR⟩

/-- `A_d` (`d ≥ 2`): `C_5[1, 1, d-1, d-1, 1]` on `2d + 1` vertices, `d^2 + 1` edges,
triangle-free, factor-critical, `Δ ≤ d`, and almost `3`-regular for `d = 3`. -/
private def sizesA (d : ℕ) : Fin 5 → ℕ
  | 0 => 1 | 1 => 1 | 2 => d - 1 | 3 => d - 1 | 4 => 1

private def graphA (d : ℕ) := c5Blow (sizesA d) (fun _ _ _ => False)

private lemma graphA_props (d : ℕ) (hd : 2 ≤ d) :
    (graphA d).CliqueFree 3 ∧
    IsFactorCritical (graphA d) ∧
    (∀ v, deg (graphA d) v = match v.1 with | 0 => 2 | 1 => d | 2 => d | 3 => d | 4 => d) ∧
    (graphA d).edgeSet.ncard = d ^ 2 + 1 ∧
    Fintype.card (Σ p : Fin 5, Fin (sizesA d p)) = 2 * d + 1 := by
  have hcf := c5Blow_cliqueFree (sizesA d) (fun _ _ _ => False)
  have hcard : Fintype.card (Σ p : Fin 5, Fin (sizesA d p)) = 2 * d + 1 := by
    rw [Fintype.card_sigma, Fin.sum_univ_five]
    simp_rw [Fintype.card_fin]; dsimp only [sizesA]; omega
  have hdeg : ∀ v : (Σ p : Fin 5, Fin (sizesA d p)),
      deg (graphA d) v = match v.1 with | 0 => 2 | 1 => d | 2 => d | 3 => d | 4 => d := by
    intro ⟨p, i⟩
    rw [deg_eq_degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    have hsum : ∀ (P : Fin 5 → Prop) [DecidablePred P],
        (Finset.univ.filter fun w : Σ q : Fin 5, Fin (sizesA d q) => P w.1).card =
          ∑ q : Fin 5, if P q then sizesA d q else 0 := by
      intro P _
      rw [Finset.card_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : P q <;> simp [hq, Fintype.card_fin]
    have hfilt : (Finset.univ.filter fun w : Σ q : Fin 5, Fin (sizesA d q) => (graphA d).Adj ⟨p, i⟩ w) =
        Finset.univ.filter fun w : Σ q : Fin 5, Fin (sizesA d q) => w.1 = p + 1 ∨ p = w.1 + 1 := by
      ext w; simp [graphA, c5Blow]
    have hP := hsum (fun q => q = p + 1 ∨ p = q + 1)
    rw [hfilt, show ((Finset.univ.filter fun w : Σ q : Fin 5, Fin (sizesA d q) =>
        w.1 = p + 1 ∨ p = w.1 + 1).card) = ∑ q : Fin 5, if q = p + 1 ∨ p = q + 1 then sizesA d q else 0
      from by convert hP, Fin.sum_univ_five]
    fin_cases p <;> simp [sizesA] <;> omega
  have hec : (graphA d).edgeSet.ncard = d ^ 2 + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
    rw [twice_edgeCard_eq_sum_deg]
    simp_rw [hdeg]
    rw [Fintype.sum_sigma, Fin.sum_univ_five]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    dsimp only [sizesA]
    have hd1 : d - 1 + 1 = d := by omega
    have : (d - 1) * d + d = d * d := by rw [← Nat.add_one_mul, hd1]
    nlinarith
  have hfc : IsFactorCritical (graphA d) := by
    rintro ⟨p, i⟩
    -- Explicit involution matching on (graphA d) \ {⟨p, i⟩}
    let f : (Σ q : Fin 5, Fin (sizesA d q)) → Option (Σ q : Fin 5, Fin (sizesA d q)) :=
      match p with
      | 0 => fun ⟨q, j⟩ =>
        match q with
        | 0 => none
        | 1 => some ⟨2, ⟨0, by simp [sizesA]; omega⟩⟩
        | 2 => if j.1 = 0 then some ⟨1, ⟨0, by simp [sizesA]⟩⟩ else some ⟨3, j⟩
        | 3 => if j.1 = 0 then some ⟨4, ⟨0, by simp [sizesA]⟩⟩ else some ⟨2, j⟩
        | 4 => some ⟨3, ⟨0, by simp [sizesA]; omega⟩⟩
      | 1 => fun ⟨q, j⟩ =>
        match q with
        | 0 => some ⟨4, ⟨0, by simp [sizesA]⟩⟩
        | 1 => none
        | 2 => some ⟨3, j⟩
        | 3 => some ⟨2, j⟩
        | 4 => some ⟨0, ⟨0, by simp [sizesA]⟩⟩
      | 2 => fun ⟨q, j⟩ =>
        match q with
        | 0 => some ⟨1, ⟨0, by simp [sizesA]⟩⟩
        | 1 => some ⟨0, ⟨0, by simp [sizesA]⟩⟩
        | 2 => if j.1 = i.1 then none else some ⟨3, j⟩
        | 3 => if j.1 = i.1 then some ⟨4, ⟨0, by simp [sizesA]⟩⟩ else some ⟨2, j⟩
        | 4 => some ⟨3, i⟩
      | 3 => fun ⟨q, j⟩ =>
        match q with
        | 0 => some ⟨4, ⟨0, by simp [sizesA]⟩⟩
        | 1 => some ⟨2, i⟩
        | 2 => if j.1 = i.1 then some ⟨1, ⟨0, by simp [sizesA]⟩⟩ else some ⟨3, j⟩
        | 3 => if j.1 = i.1 then none else some ⟨2, j⟩
        | 4 => some ⟨0, ⟨0, by simp [sizesA]⟩⟩
      | 4 => fun ⟨q, j⟩ =>
        match q with
        | 0 => some ⟨1, ⟨0, by simp [sizesA]⟩⟩
        | 1 => some ⟨0, ⟨0, by simp [sizesA]⟩⟩
        | 2 => some ⟨3, j⟩
        | 3 => some ⟨2, j⟩
        | 4 => none
    have h5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    have hadj : ∀ u v, f u = some v → (graphA d).Adj u v := by
      rintro ⟨q1, j1⟩ ⟨q2, j2⟩ h
      rcases h5 p with rfl | rfl | rfl | rfl | rfl <;>
        rcases h5 q1 with rfl | rfl | rfl | rfl | rfl <;>
        dsimp only [f] at h <;> (try split_ifs at h) <;>
        cases h <;> simp [graphA, c5Blow]
    have hsym : ∀ u v, f u = some v → f v = some u := by
      rintro ⟨q1, j1⟩ ⟨q2, j2⟩ h
      rcases h5 p with rfl | rfl | rfl | rfl | rfl <;>
        rcases h5 q1 with rfl | rfl | rfl | rfl | rfl <;>
        dsimp only [f] at h <;> (try split_ifs at h) <;>
        cases h <;> dsimp only [f] <;> (try split_ifs) <;>
        first
        | rfl
        | contradiction
        | (exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext (by (try have := j1.2); simp [sizesA] at *; omega)))))
        | (exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext (by (try have := j1.2); simp [sizesA] at *; omega)))))
    refine ⟨matchingOfInv (graphA d) f hadj hsym, matchingOfInv_isMatching _ _ _ _, ?_⟩
    ext ⟨q, j⟩
    simp only [matchingOfInv, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases h5 p with rfl | rfl | rfl | rfl | rfl <;>
      rcases h5 q with rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [f] <;> (try split_ifs) <;>
      simp [Sigma.ext_iff, Fin.ext_iff] <;> (try (have := i.2; have := j.2; simp [sizesA] at *; omega))
  exact ⟨hcf, hfc, hdeg, hec, hcard⟩

/-- General matching lemma for `c5Blow` when we know `m_p` edge counts between `(p, p+1)`! -/
private lemma c5Blow_pm_of_split {s : Fin 5 → ℕ} {forb : Fin 5 → ℕ → ℕ → Prop}
    (v : Σ p : Fin 5, Fin (s p))
    (L R : Fin 5 → Finset ℕ)
    (hL_sub : ∀ p, L p ⊆ (Finset.range (s p)).filter (fun i => ¬ (p = v.1 ∧ i = v.2.1)))
    (hR_sub : ∀ p, R p ⊆ (Finset.range (s p)).filter (fun i => ¬ (p = v.1 ∧ i = v.2.1)))
    (hdisj : ∀ p, Disjoint (L p) (R p))
    (hcov : ∀ p i, i < s p → ¬ (p = v.1 ∧ i = v.2.1) → i ∈ L p ∨ i ∈ R p)
    (hmatch : ∀ p : Fin 5, ∃ e : {i // i ∈ R p} ≃ {j // j ∈ L (p + 1)},
      ∀ x, ¬ forb p x.1 (e x).1) :
    ∃ M : (c5Blow s forb).Subgraph, M.IsMatching ∧ M.verts = {v}ᶜ := by
  let f : (Σ p : Fin 5, Fin (s p)) → Option (Σ p : Fin 5, Fin (s p)) := fun ⟨p, i⟩ =>
    if hR : i.1 ∈ R p then
      let j := ((hmatch p).choose ⟨i.1, hR⟩).1
      have hj : j < s (p + 1) := (Finset.mem_range.mp (Finset.mem_filter.mp (hL_sub (p + 1) ((hmatch p).choose ⟨i.1, hR⟩).2)).1)
      some ⟨p + 1, ⟨j, hj⟩⟩
    else if hL : i.1 ∈ L p then
      let pm : Fin 5 := p - 1
      have hpm : pm + 1 = p := sub_add_cancel p 1
      have hLp : i.1 ∈ L (pm + 1) := hpm.symm ▸ hL
      let j := ((hmatch pm).choose.symm ⟨i.1, hLp⟩).1
      have hj : j < s pm := Finset.mem_range.mp (Finset.mem_filter.mp (hR_sub pm ((hmatch pm).choose.symm ⟨i.1, hLp⟩).2)).1
      some ⟨pm, ⟨j, hj⟩⟩
    else none
  have hadj : ∀ u w, f u = some w → (c5Blow s forb).Adj u w := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h; simp only [f] at h
    split_ifs at h with hR hL
    · cases h; left; exact ⟨rfl, (hmatch p).choose_spec ⟨i.1, hR⟩⟩
    · cases h; right
      have hpm : p - 1 + 1 = p := sub_add_cancel p 1
      refine ⟨hpm.symm, ?_⟩
      have hsp := (hmatch (p - 1)).choose_spec ((hmatch (p - 1)).choose.symm ⟨i.1, hpm.symm ▸ hL⟩)
      simp only [Equiv.apply_symm_apply] at hsp
      exact hsp
  have hsig_eq : ∀ {q r : Fin 5} (hqr : q = r) {x : Fin (s q)} {y : Fin (s r)},
      x.1 = y.1 → (⟨q, x⟩ : Σ k : Fin 5, Fin (s k)) = ⟨r, y⟩ := by
    rintro q _ rfl x y hxy; exact congrArg (Sigma.mk q) (Fin.ext hxy)
  have hsym : ∀ u w, f u = some w → f w = some u := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h; simp only [f] at h ⊢
    split_ifs at h with hR hL
    · cases h
      have hmemL : ((hmatch p).choose ⟨i.1, hR⟩).1 ∈ L (p + 1) := ((hmatch p).choose ⟨i.1, hR⟩).2
      have hnotR : ((hmatch p).choose ⟨i.1, hR⟩).1 ∉ R (p + 1) := Finset.disjoint_left.mp (hdisj (p + 1)) hmemL
      rw [dif_neg hnotR, dif_pos hmemL]
      simp only [Option.some.injEq]
      have hpm : p + 1 - 1 = p := add_sub_cancel_right p 1
      apply hsig_eq hpm
      dsimp only
      have hback := congrArg Subtype.val ((hmatch p).choose.symm_apply_apply ⟨i.1, hR⟩)
      have hgen : ∀ (k : Fin 5) (hk : k = p) (x : {a // a ∈ L (k + 1)}),
          x.1 = ((hmatch p).choose ⟨i.1, hR⟩).1 → ((hmatch k).choose.symm x).1 = i.1 := by
        rintro k rfl x hx
        have : x = (hmatch k).choose ⟨i.1, hR⟩ := Subtype.ext hx
        rw [this]; exact congrArg Subtype.val ((hmatch k).choose.symm_apply_apply ⟨i.1, hR⟩)
      exact hgen (p + 1 - 1) hpm _ rfl
    · cases h
      have hpm : p - 1 + 1 = p := sub_add_cancel p 1
      have hmemR : ((hmatch (p - 1)).choose.symm ⟨i.1, hpm.symm ▸ hL⟩).1 ∈ R (p - 1) :=
        ((hmatch (p - 1)).choose.symm ⟨i.1, hpm.symm ▸ hL⟩).2
      rw [dif_pos hmemR]
      simp only [Option.some.injEq]
      apply hsig_eq hpm
      exact congrArg Subtype.val ((hmatch (p - 1)).choose.apply_symm_apply ⟨i.1, hpm.symm ▸ hL⟩)
  refine ⟨matchingOfInv _ f hadj hsym, matchingOfInv_isMatching _ f hadj hsym, ?_⟩
  ext ⟨p, i⟩
  simp only [matchingOfInv, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff, f]
  constructor
  · intro hs heq; cases heq
    split_ifs at hs with hR hL
    · exact (Finset.mem_filter.mp (hR_sub p hR)).2 ⟨rfl, rfl⟩
    · exact (Finset.mem_filter.mp (hL_sub p hL)).2 ⟨rfl, rfl⟩
    · simp at hs
  · intro hne
    have hnot : ¬ (p = v.1 ∧ i.1 = v.2.1) := by
      rcases v with ⟨pv, iv⟩; rintro ⟨hp, hi⟩; apply hne; cases hp; exact congrArg _ (Fin.ext hi)
    rcases hcov p i.1 i.2 hnot with hL | hR
    · by_cases hR' : i.1 ∈ R p <;> simp [hR', hL]
    · simp [hR]

/-- Explicit `B_{4t+2}` = `C_5[2t+1, 2t+1, 2t+1, 2t+1, 2t+1]` for all `t ≥ 0`. -/
private lemma exists_B_4t2 (t : ℕ) :
    ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ IsFactorCritical G ∧ IsAlmostReg G (4 * t + 2) ∧ matchNum G = 5 * t + 2 := by
  let s := 2 * t + 1
  let sz : Fin 5 → ℕ := fun _ => s
  let G := c5Blow sz (fun _ _ _ => False)
  have hcf := c5Blow_cliqueFree sz (fun _ _ _ => False)
  have hcard : Fintype.card (Σ p : Fin 5, Fin (sz p)) = 2 * (5 * t + 2) + 1 := by
    rw [Fintype.card_sigma, Fin.sum_univ_five]; simp [sz, s]; omega
  have hreg : IsAlmostReg G (4 * t + 2) := by
    have hev : Even (4 * t + 2) := ⟨2 * t + 1, by omega⟩
    simp only [IsAlmostReg, hev, ↓reduceIte]
    rintro ⟨p, i⟩
    change deg G ⟨p, i⟩ = 4 * t + 2
    rw [deg_eq_degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    have hsum : ∀ (P : Fin 5 → Prop) [DecidablePred P],
        (Finset.univ.filter fun w : Σ q : Fin 5, Fin (sz q) => P w.1).card =
          ∑ q : Fin 5, if P q then sz q else 0 := by
      intro P _
      rw [Finset.card_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : P q <;> simp [hq, Fintype.card_fin]
    have hfilt : (Finset.univ.filter fun w : Σ q : Fin 5, Fin (sz q) => G.Adj ⟨p, i⟩ w) =
        Finset.univ.filter fun w : Σ q : Fin 5, Fin (sz q) => w.1 = p + 1 ∨ p = w.1 + 1 := by
      ext w; simp [G, c5Blow]
    have hP := hsum (fun q => q = p + 1 ∨ p = q + 1)
    rw [hfilt, show ((Finset.univ.filter fun w : Σ q : Fin 5, Fin (sz q) =>
        w.1 = p + 1 ∨ p = w.1 + 1).card) = ∑ q : Fin 5, if q = p + 1 ∨ p = q + 1 then sz q else 0
      from by convert hP, Fin.sum_univ_five]
    fin_cases p <;> simp [sz, s] <;> omega
  have hfc : IsFactorCritical G := by
    rintro ⟨p0, i0⟩
    -- Shift indices so p0 becomes 0
    let drop : Fin 5 → Finset ℕ := fun p =>
      if p = p0 then (Finset.range s).erase i0.1 else Finset.range s
    have hdrop_card : ∀ p, (drop p).card = if p = p0 then 2 * t else 2 * t + 1 := by
      intro p; by_cases hp : p = p0
      · simp only [drop, hp, ↓reduceIte]
        have hi_lt : i0.1 < s := by have := i0.2; simpa [sz] using this
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi_lt), Finset.card_range]; dsimp only [s]; omega
      · simp only [drop, hp, ↓reduceIte, Finset.card_range, s]
    -- Target edge counts m_p starting at p0: m(p0)=t, m(p0+1)=t+1, m(p0+2)=t, m(p0+3)=t+1, m(p0+4)=t
    let m : Fin 5 → ℕ := fun p => if p - p0 = 1 ∨ p - p0 = 3 then t + 1 else t
    -- Split each drop p into L p (size m (p - 1)) and R p (size m p)
    have hsplit : ∀ p, ∃ (Lp Rp : Finset ℕ), Disjoint Lp Rp ∧ Lp ∪ Rp = drop p ∧
        Lp.card = m (p - 1) ∧ Rp.card = m p := by
      intro p
      have hsum : m (p - 1) + m p = (drop p).card := by
        rw [hdrop_card p]
        fin_cases p <;> fin_cases p0 <;> dsimp only [m] <;>
          (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]) <;>
          (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]) <;>
          (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]) <;> omega
      obtain ⟨Lp, hLp_sub, hLp_card⟩ := Finset.exists_subset_card_eq (s := drop p) (n := m (p - 1)) (by omega)
      refine ⟨Lp, drop p \ Lp, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLp_sub, hLp_card, ?_⟩
      rw [Finset.card_sdiff_of_subset hLp_sub, hLp_card]; omega
    let L : Fin 5 → Finset ℕ := fun p => (hsplit p).choose
    let R : Fin 5 → Finset ℕ := fun p => (hsplit p).choose_spec.choose
    refine c5Blow_pm_of_split ⟨p0, i0⟩ L R ?_ ?_ ?_ ?_ ?_
    · intro p x hx
      have hsub := (hsplit p).choose_spec.choose_spec.2.1
      have : x ∈ drop p := hsub ▸ Finset.mem_union_left _ hx
      simp only [drop] at this; split_ifs at this with hp
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp this).2, fun ⟨_, hi⟩ => (Finset.mem_erase.mp this).1 hi⟩
      · exact Finset.mem_filter.mpr ⟨this, fun ⟨h, _⟩ => hp h⟩
    · intro p x hx
      have hsub := (hsplit p).choose_spec.choose_spec.2.1
      have : x ∈ drop p := hsub ▸ Finset.mem_union_right _ hx
      simp only [drop] at this; split_ifs at this with hp
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp this).2, fun ⟨_, hi⟩ => (Finset.mem_erase.mp this).1 hi⟩
      · exact Finset.mem_filter.mpr ⟨this, fun ⟨h, _⟩ => hp h⟩
    · intro p; exact (hsplit p).choose_spec.choose_spec.1
    · intro p i hi hnot
      have hsub := (hsplit p).choose_spec.choose_spec.2.1
      have hmem : i ∈ drop p := by
        simp only [drop]; split_ifs with hp
        · exact Finset.mem_erase.mpr ⟨fun he => hnot ⟨hp, he⟩, Finset.mem_range.mpr hi⟩
        · exact Finset.mem_range.mpr hi
      rw [← hsub] at hmem; exact Finset.mem_union.mp hmem
    · intro p
      have hcR : (R p).card = m p := (hsplit p).choose_spec.choose_spec.2.2.2
      have hcL : (L (p + 1)).card = m p := by
        have h1 : (L (p + 1)).card = m (p + 1 - 1) := (hsplit (p + 1)).choose_spec.choose_spec.2.2.1
        rw [add_sub_cancel_right] at h1; exact h1
      have hcard_eq : (R p).card = (L (p + 1)).card := hcR.trans hcL.symm
      exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_eq]),
        fun _ => not_false⟩
  have hnu : matchNum G = 5 * t + 2 := by
    haveI : Nonempty (Σ p : Fin 5, Fin (sz p)) := ⟨⟨0, ⟨0, by simp [sz, s]⟩⟩⟩
    have := card_of_isFactorCritical hfc; omega
  let eqv := Fintype.equivFin (Σ p : Fin 5, Fin (sz p))
  let G' := SimpleGraph.map eqv.toEmbedding G
  let iso : G ≃g G' := {
    toEquiv := eqv
    map_rel_iff' := fun {a b} => by
      simp only [G', SimpleGraph.map_adj']
      constructor
      · rintro ⟨_, x, y, hxy, hx, hy⟩; rwa [eqv.injective hx, eqv.injective hy] at hxy
      · intro hab; exact ⟨eqv.injective.ne hab.ne, a, b, hab, rfl, rfl⟩
  }
  refine ⟨Fintype.card (Σ p : Fin 5, Fin (sz p)), by omega, G', ?_, ?_, ?_, ?_⟩
  · intro s hs; apply hcf (s.map iso.symm.toEquiv.toEmbedding)
    exact ⟨fun x hx y hy hne => by
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      exact iso.symm.map_rel_iff.mpr (hs.1 hx' hy' (fun h => hne (by rw [h]))), by simp [hs.2]⟩
  · intro v
    obtain ⟨M, hM, hv⟩ := hfc (iso.symm v)
    let M' : G'.Subgraph := {
      verts := iso '' M.verts
      Adj := fun x y => M.Adj (iso.symm x) (iso.symm y)
      adj_sub := fun h => iso.symm.map_rel_iff.mp (M.adj_sub h)
      edge_vert := fun h => ⟨iso.symm _, M.edge_vert h, iso.apply_symm_apply _⟩
      symm := ⟨fun _ _ h => M.adj_symm h⟩
    }
    refine ⟨M', ?_, ?_⟩
    · intro x hx
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', hu⟩ := hM hx'
      exact ⟨iso y', by simpa [M'] using hy', fun y hy => by
        change M.Adj (iso.symm (iso x')) (iso.symm y) at hy
        rw [iso.symm_apply_apply] at hy
        have h := hu (iso.symm y) hy
        exact iso.symm_apply_eq.mp h⟩
    · ext x; simp only [M', hv, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x', hx', rfl⟩ heq; exact hx' (by rw [← heq]; simp)
      · intro hne; exact ⟨iso.symm x, fun he => hne (by rw [← iso.apply_symm_apply x, he, iso.apply_symm_apply]), iso.apply_symm_apply x⟩
  · have hev : Even (4 * t + 2) := ⟨2 * t + 1, by omega⟩
    simp only [IsAlmostReg, hev, ↓reduceIte] at hreg ⊢
    intro v
    have hset : {y | G'.Adj v y} = iso '' {x | G.Adj (iso.symm v) x} := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_image]
      exact ⟨fun hy => ⟨iso.symm y, iso.symm.map_rel_iff.mpr hy, iso.apply_symm_apply y⟩,
        fun ⟨x, hx, he⟩ => he ▸ by simpa using iso.map_rel_iff.mpr hx⟩
    rw [hset, Set.ncard_image_of_injective _ iso.injective]; exact hreg (iso.symm v)
  · have := card_of_isFactorCritical (G := G') (by
      intro v; obtain ⟨M, hM, hv⟩ := hfc (iso.symm v)
      exact ⟨{
        verts := iso '' M.verts
        Adj := fun x y => M.Adj (iso.symm x) (iso.symm y)
        adj_sub := fun h => iso.symm.map_rel_iff.mp (M.adj_sub h)
        edge_vert := fun h => ⟨iso.symm _, M.edge_vert h, iso.apply_symm_apply _⟩
        symm := ⟨fun _ _ h => M.adj_symm h⟩
      }, fun x hx => by
          obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', hu⟩ := hM hx'
          exact ⟨iso y', by simpa using hy', fun y hy => by
            change M.Adj (iso.symm (iso x')) (iso.symm y) at hy
            rw [iso.symm_apply_apply] at hy
            have h := hu (iso.symm y) hy
            exact iso.symm_apply_eq.mp h⟩,
      by ext x; simp only [hv, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
         exact ⟨fun ⟨x', hx', h⟩ he => hx' (by rw [← h] at he; exact (iso.symm_apply_eq.mpr he.symm).symm),
           fun hne => ⟨iso.symm x, fun he => hne (by rw [← iso.apply_symm_apply x, he, iso.apply_symm_apply]), iso.apply_symm_apply x⟩⟩⟩)
    rw [Fintype.card_fin] at this; omega

/-- Transport a triangle-free factor-critical (almost) `d`-regular graph to `Fin n`. -/
private lemma exists_Z_fin_of_iso {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {d ν : ℕ} (hcf : G.CliqueFree 3) (hfc : IsFactorCritical G)
    (hreg : IsAlmostReg G d) (hcard : Fintype.card V = 2 * ν + 1) :
    ∃ (n : ℕ), 0 < n ∧ ∃ G' : SimpleGraph (Fin n),
      G'.CliqueFree 3 ∧ IsFactorCritical G' ∧ IsAlmostReg G' d ∧ matchNum G' = ν := by
  let eqv := Fintype.equivFin V
  let G' := SimpleGraph.map eqv.toEmbedding G
  let iso : G ≃g G' := {
    toEquiv := eqv
    map_rel_iff' := fun {a b} => by
      simp only [G', SimpleGraph.map_adj']
      constructor
      · rintro ⟨_, x, y, hxy, hx, hy⟩; rwa [eqv.injective hx, eqv.injective hy] at hxy
      · intro hab; exact ⟨eqv.injective.ne hab.ne, a, b, hab, rfl, rfl⟩
  }
  have hcf' : G'.CliqueFree 3 := by
    intro s hs; apply hcf (s.map iso.symm.toEquiv.toEmbedding)
    exact ⟨fun x hx y hy hne => by
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      exact iso.symm.map_rel_iff.mpr (hs.1 hx' hy' (fun h => hne (by rw [h]))), by simp [hs.2]⟩
  have hfc' : IsFactorCritical G' := by
    intro v; obtain ⟨M, hM, hv⟩ := hfc (iso.symm v)
    refine ⟨{
      verts := iso '' M.verts
      Adj := fun x y => M.Adj (iso.symm x) (iso.symm y)
      adj_sub := fun h => iso.symm.map_rel_iff.mp (M.adj_sub h)
      edge_vert := fun h => ⟨iso.symm _, M.edge_vert h, iso.apply_symm_apply _⟩
      symm := ⟨fun _ _ h => M.adj_symm h⟩
    }, fun x hx => by
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', hu⟩ := hM hx'
        exact ⟨iso y', by simpa using hy', fun y hy => by
          change M.Adj (iso.symm (iso x')) (iso.symm y) at hy
          rw [iso.symm_apply_apply] at hy
          have h := hu (iso.symm y) hy
          exact iso.symm_apply_eq.mp h⟩,
    by ext x; simp only [hv, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
       exact ⟨fun ⟨x', hx', h⟩ he => hx' (by rw [← h] at he; exact (iso.symm_apply_eq.mpr he.symm).symm),
         fun hne => ⟨iso.symm x, fun he => hne (by rw [← iso.apply_symm_apply x, he, iso.apply_symm_apply]), iso.apply_symm_apply x⟩⟩⟩
  have hdeg_eq : ∀ v : Fin (Fintype.card V), {y | G'.Adj v y}.ncard = {x | G.Adj (iso.symm v) x}.ncard := by
    intro v
    have hset : {y | G'.Adj v y} = iso '' {x | G.Adj (iso.symm v) x} := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_image]
      exact ⟨fun hy => ⟨iso.symm y, iso.symm.map_rel_iff.mpr hy, iso.apply_symm_apply y⟩,
        fun ⟨x, hx, he⟩ => he ▸ by simpa using iso.map_rel_iff.mpr hx⟩
    rw [hset, Set.ncard_image_of_injective _ iso.injective]
  have hreg' : IsAlmostReg G' d := by
    unfold IsAlmostReg at hreg ⊢
    split_ifs at hreg ⊢
    · intro v; rw [hdeg_eq v]; exact hreg (iso.symm v)
    · obtain ⟨v0, hv0, ho⟩ := hreg
      exact ⟨iso v0, by rw [hdeg_eq]; simpa using hv0, fun u hne => by
        rw [hdeg_eq]; exact ho (iso.symm u) (fun he => hne (by rw [← iso.apply_symm_apply u, he]))⟩
  haveI : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
  have hnu' : matchNum G' = ν := by
    have h1 := card_of_isFactorCritical hfc'
    have h2 : Fintype.card (Fin (Fintype.card V)) = Fintype.card V := Fintype.card_fin _
    omega
  exact ⟨Fintype.card V, by omega, G', hcf', hfc', hreg', hnu'⟩

/-- `A_3` witnesses `Z 3 ≤ 3`. -/
private lemma exists_Z_3 :
    ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ IsFactorCritical G ∧ IsAlmostReg G 3 ∧ matchNum G = 3 := by
  have ⟨hcf, hfc, hdeg, _, hcard⟩ := graphA_props 3 (by omega)
  haveI : Nonempty (Σ p : Fin 5, Fin (sizesA 3 p)) := ⟨⟨0, ⟨0, by simp [sizesA]⟩⟩⟩
  refine exists_Z_fin_of_iso hcf hfc ?_ (by omega)
  have hne : ¬ Even 3 := by decide
  simp only [IsAlmostReg, hne, ↓reduceIte]
  refine ⟨⟨0, ⟨0, by simp [sizesA]⟩⟩, ?_, ?_⟩
  · change deg (graphA 3) _ = 2; rw [hdeg]
  · rintro ⟨p, i⟩ hne'
    change deg (graphA 3) _ = 3; rw [hdeg]
    fin_cases p
    · exfalso; apply hne'; exact congrArg (Sigma.mk 0) (Fin.ext (by have := i.2; simp [sizesA] at this; omega))
    · rfl
    · rfl
    · rfl
    · rfl

/-- Matching helper: given `R ⊆ ℕ`, `L ⊆ ℕ` of equal card `m ≥ 2` and a forbidden relation
with at most 1 forbidden partner on each side, obtain a matching `Equiv`. -/
private lemma finset_pm_miss_le_one {R L : Finset ℕ} {forb : ℕ → ℕ → Prop}
    (hcard : R.card = L.card) (hm : 2 ≤ R.card)
    (hL : ∀ i ∈ R, (L.filter fun j => forb i j).card ≤ 1)
    (hR : ∀ j ∈ L, (R.filter fun i => forb i j).card ≤ 1) :
    ∃ e : {i // i ∈ R} ≃ {j // j ∈ L}, ∀ x, ¬ forb x.1 (e x).1 := by
  set m := R.card
  let eR : Fin m ≃ {i // i ∈ R} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let eL : Fin m ≃ {j // j ∈ L} := (Fintype.equivFinOfCardEq (by simp [m, hcard])).symm
  let rel : Fin m → Fin m → Prop := fun a b => ¬ forb (eR a).1 (eL b).1
  have hL' : ∀ a : Fin m, (Finset.univ.filter fun b : Fin m => ¬ rel a b).card ≤ 1 := by
    intro a
    have himg : (Finset.univ.filter fun b : Fin m => ¬ rel a b).image (fun b => (eL b).1) ⊆
        L.filter fun j => forb (eR a).1 j := by
      intro j hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have := (Finset.mem_filter.mp hb).2; simp only [rel, not_not] at this
      exact Finset.mem_filter.mpr ⟨(eL b).2, this⟩
    have hinj : Function.Injective (fun b : Fin m => (eL b).1) :=
      fun b1 b2 h => eL.injective (Subtype.ext h)
    calc _ = ((Finset.univ.filter fun b : Fin m => ¬ rel a b).image (fun b => (eL b).1)).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (L.filter fun j => forb (eR a).1 j).card := Finset.card_le_card himg
      _ ≤ 1 := hL (eR a).1 (eR a).2
  have hR' : ∀ b : Fin m, (Finset.univ.filter fun a : Fin m => ¬ rel a b).card ≤ 1 := by
    intro b
    have himg : (Finset.univ.filter fun a : Fin m => ¬ rel a b).image (fun a => (eR a).1) ⊆
        R.filter fun i => forb i (eL b).1 := by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      have := (Finset.mem_filter.mp ha).2; simp only [rel, not_not] at this
      exact Finset.mem_filter.mpr ⟨(eR a).2, this⟩
    have hinj : Function.Injective (fun a : Fin m => (eR a).1) :=
      fun a1 a2 h => eR.injective (Subtype.ext h)
    calc _ = ((Finset.univ.filter fun a : Fin m => ¬ rel a b).image (fun a => (eR a).1)).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (R.filter fun i => forb i (eL b).1).card := Finset.card_le_card himg
      _ ≤ 1 := hR (eL b).1 (eL b).2
  obtain ⟨e, he⟩ := bipartite_pm_miss_le_one hm rel (by intro a; convert hL' a) (by intro b; convert hR' b)
  exact ⟨eR.symm.trans (e.trans eL), fun x => by simpa [rel] using he (eR.symm x)⟩

/-- Helper for `c5Blow` degree computation. -/
private lemma c5Blow_deg (s : Fin 5 → ℕ) (forb : Fin 5 → ℕ → ℕ → Prop)
    (p : Fin 5) (i : Fin (s p)) :
    deg (c5Blow s forb) ⟨p, i⟩ =
      ((Finset.range (s (p + 1))).filter fun j => ¬ forb p i.1 j).card +
      ((Finset.range (s (p - 1))).filter fun j => ¬ forb (p - 1) j i.1).card := by
  rw [deg_eq_degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hdisj : p + 1 ≠ p - 1 := by fin_cases p <;> decide
  have hsplit : (Finset.univ.filter fun v : Σ q : Fin 5, Fin (s q) => (c5Blow s forb).Adj ⟨p, i⟩ v).card =
      (Finset.univ.filter fun j : Fin (s (p + 1)) => ¬ forb p i.1 j.1).card +
      (Finset.univ.filter fun j : Fin (s (p - 1)) => ¬ forb (p - 1) j.1 i.1).card := by
    let S1 := (Finset.univ.filter fun j : Fin (s (p + 1)) => ¬ forb p i.1 j.1).image
      fun j => (⟨p + 1, j⟩ : Σ q : Fin 5, Fin (s q))
    let S2 := (Finset.univ.filter fun j : Fin (s (p - 1)) => ¬ forb (p - 1) j.1 i.1).image
      fun j => (⟨p - 1, j⟩ : Σ q : Fin 5, Fin (s q))
    have heq : (Finset.univ.filter fun v : Σ q : Fin 5, Fin (s q) => (c5Blow s forb).Adj ⟨p, i⟩ v) = S1 ∪ S2 := by
      ext ⟨q, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, S1, S2]
      change (q = p + 1 ∧ ¬ forb p i.1 j.1) ∨ (p = q + 1 ∧ ¬ forb q j.1 i.1) ↔ _
      constructor
      · rintro (⟨hq, hf⟩ | ⟨hq, hf⟩)
        · left; subst hq; exact ⟨j, hf, rfl⟩
        · right; have hqp : q = p - 1 := by rw [hq]; abel
          subst hqp; exact ⟨j, hf, rfl⟩
      · rintro (⟨j', hf, he⟩ | ⟨j', hf, he⟩)
        · cases he; left; exact ⟨rfl, hf⟩
        · cases he; right; exact ⟨(sub_add_cancel p 1).symm, hf⟩
    have hd : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j2, _, he⟩ := Finset.mem_image.mp h2
      exact hdisj (congrArg Sigma.fst he).symm
    rw [heq, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)]
  rw [hsplit]
  have hfin : ∀ (m : ℕ) (P : ℕ → Prop),
      (Finset.univ.filter fun j : Fin m => P j.1).card = ((Finset.range m).filter P).card := by
    intro m P
    refine Finset.card_bij (fun j _ => j.1)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
  rw [show ((Finset.univ.filter fun j : Fin (s (p + 1)) => ¬ forb p i.1 j.1).card) =
        ((Finset.range (s (p + 1))).filter fun j => ¬ forb p i.1 j).card from
      by convert hfin (s (p + 1)) (fun j => ¬ forb p i.1 j),
    show ((Finset.univ.filter fun j : Fin (s (p - 1)) => ¬ forb (p - 1) j.1 i.1).card) =
        ((Finset.range (s (p - 1))).filter fun j => ¬ forb (p - 1) j i.1).card from
      by convert hfin (s (p - 1)) (fun j => ¬ forb (p - 1) j i.1)]

/-- Helper to split `drop : Fin 5 → Finset ℕ` by target edge counts `m : Fin 5 → ℕ`. -/
private lemma c5_split_exists {s : Fin 5 → ℕ} {v : Σ p : Fin 5, Fin (s p)} {m : Fin 5 → ℕ}
    (hsum : ∀ p : Fin 5, m (p - 1) + m p = s p - (if p = v.1 then 1 else 0)) :
    ∃ L R : Fin 5 → Finset ℕ,
      (∀ p, L p ⊆ (Finset.range (s p)).filter (fun i => ¬ (p = v.1 ∧ i = v.2.1))) ∧
      (∀ p, R p ⊆ (Finset.range (s p)).filter (fun i => ¬ (p = v.1 ∧ i = v.2.1))) ∧
      (∀ p, Disjoint (L p) (R p)) ∧
      (∀ p i, i < s p → ¬ (p = v.1 ∧ i = v.2.1) → i ∈ L p ∨ i ∈ R p) ∧
      (∀ p, (L p).card = m (p - 1)) ∧ (∀ p, (R p).card = m p) := by
  let drop : Fin 5 → Finset ℕ := fun p =>
    (Finset.range (s p)).filter (fun i => ¬ (p = v.1 ∧ i = v.2.1))
  have hdc : ∀ p, (drop p).card = s p - (if p = v.1 then 1 else 0) := by
    intro p; by_cases hp : p = v.1
    · have : drop p = (Finset.range (s p)).erase v.2.1 := by ext i; simp [drop, hp, and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_range.mpr (hp ▸ v.2.2)), Finset.card_range]
      simp [hp]
    · have : drop p = Finset.range (s p) := by ext i; simp [drop, hp]
      rw [this, Finset.card_range]; simp [hp]
  have hsp : ∀ p, ∃ Lp Rp : Finset ℕ, Disjoint Lp Rp ∧ Lp ∪ Rp = drop p ∧
      Lp.card = m (p - 1) ∧ Rp.card = m p := by
    intro p
    obtain ⟨Lp, hLp, hLc⟩ := Finset.exists_subset_card_eq (s := drop p) (n := m (p - 1))
      (by rw [hdc p, ← hsum p]; omega)
    refine ⟨Lp, drop p \ Lp, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLp, hLc, ?_⟩
    rw [Finset.card_sdiff_of_subset hLp, hLc, hdc p, ← hsum p]; omega
  refine ⟨fun p => (hsp p).choose, fun p => (hsp p).choose_spec.choose,
    fun p x hx => by
      have := (hsp p).choose_spec.choose_spec.2.1
      change x ∈ drop p; rw [← this]; exact Finset.mem_union_left _ hx,
    fun p x hx => by
      have := (hsp p).choose_spec.choose_spec.2.1
      change x ∈ drop p; rw [← this]; exact Finset.mem_union_right _ hx,
    fun p => (hsp p).choose_spec.choose_spec.1,
    fun p i hi hnot => Finset.mem_union.mp (by
      have := (hsp p).choose_spec.choose_spec.2.1; rw [this]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hnot⟩),
    fun p => (hsp p).choose_spec.choose_spec.2.2.1,
    fun p => (hsp p).choose_spec.choose_spec.2.2.2⟩

/-- Explicit `B_{4t}` (`t ≥ 1`) witnessing `Z (4t) ≤ 5t`. -/
private lemma exists_B_4t (t : ℕ) (ht : 1 ≤ t) :
    ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ IsFactorCritical G ∧ IsAlmostReg G (4 * t) ∧ matchNum G = 5 * t := by
  let sz : Fin 5 → ℕ
    | 0 => 2 * t - 1 | 1 => 2 * t | 2 => 2 * t + 1 | 3 => 2 * t + 1 | 4 => 2 * t
  let forb : Fin 5 → ℕ → ℕ → Prop := fun p i j => p = 2 ∧ i = j
  let G := c5Blow sz forb
  have hcf := c5Blow_cliqueFree sz forb
  have hcard : Fintype.card (Σ p : Fin 5, Fin (sz p)) = 2 * (5 * t) + 1 := by
    rw [Fintype.card_sigma, Fin.sum_univ_five]; simp [sz]; omega
  have hreg : IsAlmostReg G (4 * t) := by
    have hev : Even (4 * t) := ⟨2 * t, by omega⟩
    simp only [IsAlmostReg, hev, ↓reduceIte]
    rintro ⟨p, i⟩
    change deg G ⟨p, i⟩ = 4 * t
    rw [c5Blow_deg]
    have h5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    rcases h5 p with rfl | rfl | rfl | rfl | rfl
    · rw [show (0 : Fin 5) + 1 = 1 by decide, show (0 : Fin 5) - 1 = 4 by decide]
      simp [forb, sz]; omega
    · rw [show (1 : Fin 5) + 1 = 2 by decide, show (1 : Fin 5) - 1 = 0 by decide]
      simp [forb, sz]; omega
    · rw [show (2 : Fin 5) + 1 = 3 by decide, show (2 : Fin 5) - 1 = 1 by decide]
      have hfst : ∀ (inst : DecidablePred (fun j => ¬ forb 2 i.1 j)),
          (@Finset.filter _ _ inst (Finset.range (sz 3))).card = 2 * t := fun inst => by
        have h1 : (@Finset.filter _ _ inst (Finset.range (sz 3))) =
            (Finset.range (2 * t + 1)).erase i.1 := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, sz, forb, true_and]
          exact ⟨fun ⟨hj, hne⟩ => ⟨Ne.symm hne, hj⟩, fun ⟨hne, hj⟩ => ⟨hj, Ne.symm hne⟩⟩
        rw [h1, Finset.card_erase_of_mem (Finset.mem_range.mpr (by simpa [sz] using i.2)), Finset.card_range]; omega
      have hsnd : ∀ (inst : DecidablePred (fun j => ¬ forb 1 j i.1)),
          (@Finset.filter _ _ inst (Finset.range (sz 1))).card = 2 * t := fun inst => by
        have h1 : (@Finset.filter _ _ inst (Finset.range (sz 1))) = Finset.range (2 * t) := by
          ext j; simp [sz, forb]
        rw [h1, Finset.card_range]
      rw [hfst _, hsnd _]; omega
    · rw [show (3 : Fin 5) + 1 = 4 by decide, show (3 : Fin 5) - 1 = 2 by decide]
      have hfst : ∀ (inst : DecidablePred (fun j => ¬ forb 3 i.1 j)),
          (@Finset.filter _ _ inst (Finset.range (sz 4))).card = 2 * t := fun inst => by
        have h1 : (@Finset.filter _ _ inst (Finset.range (sz 4))) = Finset.range (2 * t) := by
          ext j; simp [sz, forb]
        rw [h1, Finset.card_range]
      have hsnd : ∀ (inst : DecidablePred (fun j => ¬ forb 2 j i.1)),
          (@Finset.filter _ _ inst (Finset.range (sz 2))).card = 2 * t := fun inst => by
        have h1 : (@Finset.filter _ _ inst (Finset.range (sz 2))) =
            (Finset.range (2 * t + 1)).erase i.1 := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, sz, forb, true_and]
          exact ⟨fun ⟨hj, hne⟩ => ⟨hne, hj⟩, fun ⟨hne, hj⟩ => ⟨hj, hne⟩⟩
        rw [h1, Finset.card_erase_of_mem (Finset.mem_range.mpr (by simpa [sz] using i.2)), Finset.card_range]; omega
      rw [hfst _, hsnd _]; omega
    · rw [show (4 : Fin 5) + 1 = 0 by decide, show (4 : Fin 5) - 1 = 3 by decide]
      simp [forb, sz]; omega
  have hfc : IsFactorCritical G := by
    rintro ⟨p0, i0⟩
    let m : Fin 5 → ℕ := match p0 with
      | 0 => ![t - 1, t + 1, t, t + 1, t - 1]
      | 1 => ![t - 1, t, t + 1, t, t]
      | 2 => ![t, t, t, t + 1, t - 1]
      | 3 => ![t - 1, t + 1, t, t, t]
      | 4 => ![t, t, t + 1, t, t - 1]
    have hsum : ∀ p : Fin 5, m (p - 1) + m p = sz p - (if p = p0 then 1 else 0) := by
      intro p; fin_cases p0 <;> fin_cases p <;> simp [m, sz] <;> omega
    by_cases ht2 : 2 ≤ t
    · obtain ⟨L, R, hLs, hRs, hdisj, hcov, hLc, hRc⟩ := c5_split_exists (s := sz) (v := ⟨p0, i0⟩) hsum
      refine c5Blow_pm_of_split ⟨p0, i0⟩ L R hLs hRs hdisj hcov fun p => ?_
      have hce : (R p).card = (L (p + 1)).card := by rw [hRc p, hLc (p + 1)]; simp [add_sub_cancel_right]
      by_cases hp2 : p = 2
      · subst hp2
        have hge2 : 2 ≤ (R 2).card := by rw [hRc 2]; fin_cases p0 <;> simp [m] <;> omega
        refine finset_pm_miss_le_one hce hge2 ?_ ?_
        · intro i _
          refine le_trans (Finset.card_le_card (t := {i}) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_singleton] at hj ⊢; exact hj.2.2.symm) (Finset.card_singleton _).le
        · intro j _
          refine le_trans (Finset.card_le_card (t := {j}) fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢; exact hi.2.2) (Finset.card_singleton _).le
      · exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hce]),
          fun _ h => hp2 h.1⟩
    · have ht1 : t = 1 := by omega
      subst ht1
      let drop : Fin 5 → Finset ℕ := fun p =>
        (Finset.range (sz p)).filter (fun i => ¬ (p = p0 ∧ i = i0.1))
      have hdc : ∀ p, (drop p).card = sz p - (if p = p0 then 1 else 0) := by
        intro p; by_cases hp : p = p0
        · have : drop p = (Finset.range (sz p)).erase i0.1 := by ext i; simp [drop, hp, and_comm]
          rw [this, Finset.card_erase_of_mem (Finset.mem_range.mpr (hp ▸ i0.2)), Finset.card_range]; simp [hp]
        · have : drop p = Finset.range (sz p) := by ext i; simp [drop, hp]
          rw [this, Finset.card_range]; simp [hp]
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hdc 2]; simp [sz]; split_ifs <;> omega : 0 < (drop 2).card)
      have h3_card : 2 ≤ (drop 3).card := by rw [hdc 3]; simp [sz]; split_ifs <;> omega
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by
        by_cases hx : x0 ∈ drop 3
        · rw [Finset.card_erase_of_mem hx]; omega
        · rw [Finset.erase_eq_of_notMem hx]; omega : 0 < ((drop 3).erase x0).card)
      have hy0_mem : y0 ∈ drop 3 := (Finset.mem_erase.mp hy0).2
      have hxy_ne : x0 ≠ y0 := (Finset.mem_erase.mp hy0).1.symm
      have hm2_ge : 1 ≤ m 2 := by fin_cases p0 <;> simp [m]
      obtain ⟨R2, hR2_sub, hR2_c, hx0_R2⟩ : ∃ R2 ⊆ drop 2, R2.card = m 2 ∧ x0 ∈ R2 := by
        obtain ⟨S, hS_sub, hS_c⟩ := Finset.exists_subset_card_eq (s := (drop 2).erase x0) (n := m 2 - 1)
          (by rw [Finset.card_erase_of_mem hx0, hdc 2]
              have h5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
              rcases h5 p0 with rfl | rfl | rfl | rfl | rfl <;> simp [m, sz])
        refine ⟨insert x0 S, Finset.insert_subset hx0 (hS_sub.trans (Finset.erase_subset _ _)), ?_, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (hS_sub h)).1 rfl), hS_c]; omega
      obtain ⟨L3, hL3_sub, hL3_c, hy0_L3⟩ : ∃ L3 ⊆ drop 3, L3.card = m 2 ∧ y0 ∈ L3 := by
        obtain ⟨S, hS_sub, hS_c⟩ := Finset.exists_subset_card_eq (s := (drop 3).erase y0) (n := m 2 - 1)
          (by rw [Finset.card_erase_of_mem hy0_mem, hdc 3]; have := hsum 3; fin_cases p0 <;> simp [m, sz] at * <;> omega)
        refine ⟨insert y0 S, Finset.insert_subset hy0_mem (hS_sub.trans (Finset.erase_subset _ _)), ?_, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (hS_sub h)).1 rfl), hS_c]; omega
      have hsp_other : ∀ p, ∃ Lp Rp : Finset ℕ, Disjoint Lp Rp ∧ Lp ∪ Rp = drop p ∧
          Lp.card = m (p - 1) ∧ Rp.card = m p ∧ (p = 2 → Rp = R2) ∧ (p = 3 → Lp = L3) := by
        intro p; fin_cases p
        · obtain ⟨Lp, hLp, hLc⟩ := Finset.exists_subset_card_eq (s := drop 0) (n := m 4)
            (by rw [hdc 0, ← hsum 0]; rw [show (0 : Fin 5) - 1 = 4 by decide]; omega)
          exact ⟨Lp, drop 0 \ Lp, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLp, hLc,
            by
              change (drop 0 \ Lp).card = m 0
              have h0 := hsum 0
              rw [show (0 : Fin 5) - 1 = 4 by decide] at h0
              have hd0' : (drop 0).card = m 4 + m 0 := (hdc 0).trans h0.symm
              rw [Finset.card_sdiff_of_subset hLp, hd0', hLc, Nat.add_sub_cancel_left],
            by simp, by simp⟩
        · obtain ⟨Lp, hLp, hLc⟩ := Finset.exists_subset_card_eq (s := drop 1) (n := m 0) (by rw [hdc 1, ← hsum 1]; simp)
          exact ⟨Lp, drop 1 \ Lp, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLp, hLc,
            by rw [Finset.card_sdiff_of_subset hLp, hLc, hdc 1, ← hsum 1]; simp, by simp, by simp⟩
        · refine ⟨drop 2 \ R2, R2, Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hR2_sub, ?_, hR2_c, fun _ => rfl, by simp⟩
          rw [Finset.card_sdiff_of_subset hR2_sub, hR2_c, hdc 2, ← hsum 2]; simp
        · refine ⟨L3, drop 3 \ L3, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hL3_sub, hL3_c, ?_, by simp, fun _ => rfl⟩
          rw [Finset.card_sdiff_of_subset hL3_sub, hL3_c, hdc 3, ← hsum 3]; simp
        · obtain ⟨Lp, hLp, hLc⟩ := Finset.exists_subset_card_eq (s := drop 4) (n := m 3) (by rw [hdc 4, ← hsum 4]; simp)
          exact ⟨Lp, drop 4 \ Lp, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLp, hLc,
            by rw [Finset.card_sdiff_of_subset hLp, hLc, hdc 4, ← hsum 4]; simp, by simp, by simp⟩
      let L : Fin 5 → Finset ℕ := fun p => (hsp_other p).choose
      let R : Fin 5 → Finset ℕ := fun p => (hsp_other p).choose_spec.choose
      refine c5Blow_pm_of_split ⟨p0, i0⟩ L R
        (fun p x hx => by
          have := (hsp_other p).choose_spec.choose_spec.2.1
          change x ∈ drop p; rw [← this]; exact Finset.mem_union_left _ hx)
        (fun p x hx => by
          have := (hsp_other p).choose_spec.choose_spec.2.1
          change x ∈ drop p; rw [← this]; exact Finset.mem_union_right _ hx)
        (fun p => (hsp_other p).choose_spec.choose_spec.1)
        (fun p i hi hnot => Finset.mem_union.mp (by
          have := (hsp_other p).choose_spec.choose_spec.2.1
          rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hnot⟩))
        (fun p => ?_)
      have hce : (R p).card = (L (p + 1)).card := by
        rw [(hsp_other p).choose_spec.choose_spec.2.2.2.1,
          (hsp_other (p + 1)).choose_spec.choose_spec.2.2.1]; simp [add_sub_cancel_right]
      by_cases hp2 : p = 2
      · subst hp2
        have hR2eq : R 2 = R2 := (hsp_other 2).choose_spec.choose_spec.2.2.2.2.1 rfl
        have hL3eq : L (2 + 1) = L3 := (hsp_other 3).choose_spec.choose_spec.2.2.2.2.2 rfl
        by_cases hge2 : 2 ≤ (R 2).card
        · refine finset_pm_miss_le_one hce hge2 ?_ ?_
          · intro i _
            refine le_trans (Finset.card_le_card (t := {i}) fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_singleton] at hj ⊢; exact hj.2.2.symm) (Finset.card_singleton _).le
          · intro j _
            refine le_trans (Finset.card_le_card (t := {j}) fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢; exact hi.2.2) (Finset.card_singleton _).le
        · have hc1 : (R 2).card = 1 := by
            have := (hsp_other 2).choose_spec.choose_spec.2.2.2.1; change (R 2).card = m 2 at this; omega
          have hReq : R 2 = {x0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hR2eq ▸ hx0_R2, fun z hz => by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
            have hx' : x0 ∈ R 2 := hR2eq ▸ hx0_R2
            rw [ha, Finset.mem_singleton] at hz hx'; rw [hz, ← hx']⟩
          have hLeq : L (2 + 1) = {y0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hL3eq ▸ hy0_L3, fun z hz => by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hce.symm.trans hc1)
            have hy' : y0 ∈ L (2 + 1) := hL3eq ▸ hy0_L3
            rw [ha, Finset.mem_singleton] at hz hy'; rw [hz, ← hy']⟩
          refine ⟨Equiv.mk
            (fun _ => ⟨y0, hLeq ▸ Finset.mem_singleton_self y0⟩)
            (fun _ => ⟨x0, hReq ▸ Finset.mem_singleton_self x0⟩)
            (fun ⟨z, hz⟩ => Subtype.ext (by rw [hReq] at hz; simp at hz; exact hz.symm))
            (fun ⟨z, hz⟩ => Subtype.ext (by rw [hLeq] at hz; simp at hz; exact hz.symm)),
            fun ⟨z, hz⟩ h => by rw [hReq] at hz; simp at hz; exact hxy_ne (hz ▸ h.2)⟩
      · exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hce]), fun _ h => hp2 h.1⟩
  haveI : Nonempty (Σ p : Fin 5, Fin (sz p)) := ⟨⟨0, ⟨0, by dsimp only [sz]; omega⟩⟩⟩
  exact exists_Z_fin_of_iso hcf hfc hreg hcard

/-- Explicit `B_{4t+1}` (`t ≥ 2`) witnessing `Z (4t+1) ≤ 5t+2`. -/
private lemma exists_B_4t1 (t : ℕ) (ht : 2 ≤ t) :
    ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ IsFactorCritical G ∧ IsAlmostReg G (4 * t + 1) ∧ matchNum G = 5 * t + 2 := by
  let s := 2 * t + 1
  let sz : Fin 5 → ℕ := fun _ => s
  let forb : Fin 5 → ℕ → ℕ → Prop := fun p i j =>
    match p with
    | 0 => (i = 0 ∧ j = 0) ∨ (1 ≤ i ∧ i ≤ t ∧ j = i)
    | 1 => t + 1 ≤ i ∧ i ≤ 2 * t ∧ j = i - (t + 1)
    | 2 => t ≤ i ∧ i ≤ 2 * t ∧ j = i
    | 3 => i < t ∧ j = t + 1 + i
    | 4 => (i = 0 ∧ j = 0) ∨ (1 ≤ i ∧ i ≤ t ∧ j = t + i)
  let G := c5Blow sz forb
  have hcf := c5Blow_cliqueFree sz forb
  have hcard : Fintype.card (Σ p : Fin 5, Fin (sz p)) = 2 * (5 * t + 2) + 1 := by
    rw [Fintype.card_sigma, Fin.sum_univ_five]; simp [sz, s]; omega
  have hcard_le_one : ∀ {S : Finset ℕ} {P : ℕ → Prop} (d : DecidablePred P) (c : ℕ),
      (∀ x ∈ S, P x → x = c) → (@Finset.filter _ P d S).card ≤ 1 := fun d c h =>
    le_trans (Finset.card_le_card (t := {c}) fun x hx =>
      Finset.mem_singleton.mpr (h x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)) (Finset.card_singleton _).le
  have hforbL : ∀ (p : Fin 5) (i : ℕ), i < s →
      ((Finset.range s).filter fun j => forb p i j).card ≤ 1 := by
    intro p i _
    fin_cases p
    · by_cases h0 : i = 0
      · exact hcard_le_one _ 0 (fun j _ hj => by rcases hj with ⟨_, rfl⟩ | ⟨h, _, _⟩ <;> omega)
      · exact hcard_le_one _ i (fun j _ hj => by rcases hj with ⟨h, _⟩ | ⟨_, _, rfl⟩ <;> omega)
    · exact hcard_le_one _ (i - (t + 1)) (fun j _ hj => hj.2.2)
    · exact hcard_le_one _ i (fun j _ hj => hj.2.2)
    · exact hcard_le_one _ (t + 1 + i) (fun j _ hj => hj.2)
    · by_cases h0 : i = 0
      · exact hcard_le_one _ 0 (fun j _ hj => by rcases hj with ⟨_, rfl⟩ | ⟨h, _, _⟩ <;> omega)
      · exact hcard_le_one _ (t + i) (fun j _ hj => by rcases hj with ⟨h, _⟩ | ⟨_, _, rfl⟩ <;> omega)
  have hforbR : ∀ (p : Fin 5) (j : ℕ), j < s →
      ((Finset.range s).filter fun i => forb p i j).card ≤ 1 := by
    intro p j _
    fin_cases p
    · by_cases h0 : j = 0
      · exact hcard_le_one _ 0 (fun i _ hi => by rcases hi with ⟨rfl, _⟩ | ⟨h, _, he⟩ <;> omega)
      · exact hcard_le_one _ j (fun i _ hi => by rcases hi with ⟨_, h⟩ | ⟨_, _, he⟩ <;> omega)
    · exact hcard_le_one _ (j + (t + 1)) (fun i _ hi => by omega)
    · exact hcard_le_one _ j (fun i _ hi => hi.2.2.symm)
    · exact hcard_le_one _ (j - (t + 1)) (fun i _ hi => by omega)
    · by_cases h0 : j = 0
      · exact hcard_le_one _ 0 (fun i _ hi => by rcases hi with ⟨rfl, _⟩ | ⟨_, _, he⟩ <;> omega)
      · exact hcard_le_one _ (j - t) (fun i _ hi => by rcases hi with ⟨_, h⟩ | ⟨_, _, he⟩ <;> omega)
  have hdeg_eq : ∀ (p : Fin 5) (i : Fin s),
      deg G ⟨p, i⟩ = if p = 0 ∧ i.1 = 0 then 4 * t else 4 * t + 1 := by
    intro p i
    rw [c5Blow_deg]
    have hdeg_add : ∀ {S1 S2 : Finset ℕ} {P1 P2 : ℕ → Prop}
        (i1 : DecidablePred (fun x => ¬ P1 x)) (i2 : DecidablePred (fun x => ¬ P2 x)),
        (@Finset.filter _ _ i1 S1).card + (@Finset.filter _ _ i2 S2).card =
          S1.card + S2.card -
            ((@Finset.filter _ _ (Classical.decPred P1) S1).card +
             (@Finset.filter _ _ (Classical.decPred P2) S2).card) := by
      intro S1 S2 P1 P2 i1 i2
      have ha : (@Finset.filter _ _ i1 S1).card + (@Finset.filter _ _ (Classical.decPred P1) S1).card = S1.card := by
        rw [add_comm]; convert Finset.card_filter_add_card_filter_not (s := S1) (p := P1) using 2
      have hb : (@Finset.filter _ _ i2 S2).card + (@Finset.filter _ _ (Classical.decPred P2) S2).card = S2.card := by
        rw [add_comm]; convert Finset.card_filter_add_card_filter_not (s := S2) (p := P2) using 2
      omega
    have hsing_eq : ∀ {S : Finset ℕ} {P : ℕ → Prop} (inst : DecidablePred P) (c : ℕ),
        c ∈ S → (∀ x ∈ S, P x ↔ x = c) → (@Finset.filter _ _ inst S).card = 1 := by
      intro S P inst c hc hiff
      have : @Finset.filter _ _ inst S = {c} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hp⟩ => (hiff x hx).mp hp, fun he => he ▸ ⟨hc, (hiff c hc).mpr rfl⟩⟩
      rw [this, Finset.card_singleton]
    have hempty_eq : ∀ {S : Finset ℕ} {P : ℕ → Prop} (inst : DecidablePred P),
        (∀ x ∈ S, ¬ P x) → (@Finset.filter _ _ inst S).card = 0 := by
      intro S P inst hno
      have : @Finset.filter _ _ inst S = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun ⟨hx, hp⟩ => hno x hx hp
      rw [this, Finset.card_empty]
    have hi : i.1 < 2 * t + 1 := i.2
    have hs_eq : s = 2 * t + 1 := rfl
    have hsn : s = 2 * t + 1 := rfl
    have h5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    have h_aux : ∀ (iv : ℕ), iv < 2 * t + 1 →
        ((Finset.range s).filter fun j => ¬ forb p iv j).card +
        ((Finset.range s).filter fun j => ¬ forb (p - 1) j iv).card =
          if p = 0 ∧ iv = 0 then 4 * t else 4 * t + 1 := by
      intro iv hi
      rcases h5 p with rfl | rfl | rfl | rfl | rfl
      · rw [hdeg_add, Finset.card_range, hsn]
        by_cases h0 : iv = 0
        · rw [hsing_eq (Classical.decPred _) 0 (Finset.mem_range.mpr (by omega)) (by intro j _; simp [forb, h0]),
              hsing_eq (Classical.decPred _) 0 (Finset.mem_range.mpr (by omega))
                (by intro j _; simp only [forb, h0, and_true]; exact ⟨fun h => h.elim id fun ⟨_, _, he⟩ => by omega, Or.inl⟩)]
          simp only [h0, and_self, ↓reduceIte]; omega
        · by_cases hle : iv ≤ t
          · rw [hsing_eq (Classical.decPred _) iv (Finset.mem_range.mpr (by omega)) (by intro j _; simp [forb, h0, hle]; omega),
                hempty_eq (Classical.decPred _) (by intro j _; simp only [forb, h0, and_false, false_or]; rintro ⟨_, _, he⟩; omega)]
            simp only [h0, and_false, ↓reduceIte]; omega
          · rw [hempty_eq (Classical.decPred _) (by intro j _; simp [forb, h0, hle]),
                hsing_eq (Classical.decPred _) (iv - t) (Finset.mem_range.mpr (by omega)) (by intro j _; simp only [forb, h0, and_false, false_or]; exact ⟨fun ⟨_, _, he⟩ => by omega, fun he => by rw [he]; exact ⟨by omega, by omega, by omega⟩⟩)]
            simp only [h0, and_false, ↓reduceIte]; omega
      · rw [hdeg_add, Finset.card_range, hsn]
        by_cases hle : iv ≤ t
        · rw [hempty_eq (Classical.decPred _) (by intro j _; simp [forb]; omega),
              hsing_eq (Classical.decPred _) iv (Finset.mem_range.mpr (by omega)) (by intro j _; simp [forb]; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte]; omega
        · rw [hsing_eq (Classical.decPred _) (iv - (t + 1)) (Finset.mem_range.mpr (by omega)) (by intro j _; simp [forb]; omega),
              hempty_eq (Classical.decPred _) (by intro j _; simp [forb]; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte]; omega
      · rw [hdeg_add, Finset.card_range, hsn]
        by_cases hlt : iv < t
        · rw [hempty_eq (Classical.decPred _) (by intro j _; simp [forb]; omega),
              hsing_eq (Classical.decPred _) (t + 1 + iv) (Finset.mem_range.mpr (by omega)) (by intro j _; simp [forb]; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte]; omega
        · rw [hsing_eq (Classical.decPred _) iv (Finset.mem_range.mpr (by omega)) (by intro j _; simp [forb]; omega),
              hempty_eq (Classical.decPred _) (by intro j _; simp [forb]; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte]; omega
      · rw [hdeg_add, Finset.card_range, hsn]
        by_cases hlt : iv < t
        · rw [hsing_eq (Classical.decPred _) (t + 1 + iv) (Finset.mem_range.mpr (by omega)) (by intro j _; simp [forb, hlt]),
              hempty_eq (Classical.decPred _) (by intro j _; simp [forb]; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte]; omega
        · rw [hempty_eq (Classical.decPred _) (by intro j _; simp [forb, hlt]),
              hsing_eq (Classical.decPred _) iv (Finset.mem_range.mpr (by omega)) (by intro j _; simp [forb]; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte]; omega
      · rw [hdeg_add, Finset.card_range, hsn]
        by_cases hle : iv ≤ t
        · rw [hsing_eq (Classical.decPred _) (if iv = 0 then 0 else t + iv) (Finset.mem_range.mpr (by split_ifs <;> omega)) (by intro j _; simp [forb]; split_ifs <;> omega),
              hempty_eq (Classical.decPred _) (by intro j _; simp [forb]; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte]; omega
        · rw [hempty_eq (Classical.decPred _) (by intro j _; simp [forb]; omega),
              hsing_eq (Classical.decPred _) (iv - (t + 1)) (Finset.mem_range.mpr (by omega)) (by intro j _; simp [forb]; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte]; omega
    convert h_aux i.1 i.2 using 2
  have hreg : IsAlmostReg G (4 * t + 1) := by
    have hodd : ¬ Even (4 * t + 1) := by rintro ⟨k, hk⟩; omega
    simp only [IsAlmostReg, hodd, ↓reduceIte]
    refine ⟨⟨0, ⟨0, by simp [sz, s]⟩⟩, ?_, ?_⟩
    · change deg G ⟨0, ⟨0, _⟩⟩ = 4 * t; rw [hdeg_eq]; simp
    · rintro ⟨p, i⟩ hne
      change deg G ⟨p, i⟩ = 4 * t + 1; rw [hdeg_eq]
      have hne' : ¬ (p = 0 ∧ i.1 = 0) := by rintro ⟨rfl, hi0⟩; apply hne; exact congrArg (Sigma.mk 0) (Fin.ext hi0)
      rw [if_neg hne']
  have hfc : IsFactorCritical G := by
    rintro ⟨p0, i0⟩
    let m : Fin 5 → ℕ := fun p => if p - p0 = 1 ∨ p - p0 = 3 then t + 1 else t
    have hsum : ∀ p : Fin 5, m (p - 1) + m p = sz p - (if p = p0 then 1 else 0) := by
      intro p
      fin_cases p <;> fin_cases p0 <;> dsimp only [m, sz, s] <;>
        (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]) <;>
        (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]) <;>
        (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]) <;> omega
    obtain ⟨L, R, hLs, hRs, hdisj, hcov, hLc, hRc⟩ := c5_split_exists (s := sz) (v := ⟨p0, i0⟩) hsum
    refine c5Blow_pm_of_split ⟨p0, i0⟩ L R hLs hRs hdisj hcov fun p => ?_
    have hce : (R p).card = (L (p + 1)).card := by rw [hRc p, hLc (p + 1)]; simp [add_sub_cancel_right]
    have hge2 : 2 ≤ (R p).card := by rw [hRc p]; dsimp only [m]; split_ifs <;> omega
    refine finset_pm_miss_le_one hce hge2 ?_ ?_
    · intro i hi
      have hsubR : R p ⊆ Finset.range s := (hRs p).trans (Finset.filter_subset _ _)
      have hsubL : L (p + 1) ⊆ Finset.range s := (hLs (p + 1)).trans (Finset.filter_subset _ _)
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsubL))
        (hforbL p i (Finset.mem_range.mp (hsubR hi)))
    · intro j hj
      have hsubR : R p ⊆ Finset.range s := (hRs p).trans (Finset.filter_subset _ _)
      have hsubL : L (p + 1) ⊆ Finset.range s := (hLs (p + 1)).trans (Finset.filter_subset _ _)
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsubR))
        (hforbR p j (Finset.mem_range.mp (hsubL hj)))
  haveI : Nonempty (Σ p : Fin 5, Fin (sz p)) := ⟨⟨0, ⟨0, by simp [sz, s]⟩⟩⟩
  exact exists_Z_fin_of_iso hcf hfc hreg hcard

/-- Explicit `B_{4t+3}` (`u = t + 1 ≥ 2`, i.e., `d = 7, 11, 15, ...`) witnessing `Z (4t+3) ≤ 5t+5`. -/
private lemma exists_B_4t3 (t : ℕ) (ht : 1 ≤ t) :
    ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ IsFactorCritical G ∧ IsAlmostReg G (4 * t + 3) ∧ matchNum G = 5 * t + 5 := by
  let u := t + 1
  have hu : 2 ≤ u := by omega
  let sz : Fin 5 → ℕ
    | 0 => 2 * u - 1 | 1 => 2 * u | 2 => 2 * u + 1 | 3 => 2 * u + 1 | 4 => 2 * u
  let forb' : Fin 5 → ℕ → ℕ → Prop := fun p i j =>
    match p with
    | 0 => (i = 0 ∧ j = 0) ∨ (1 ≤ i ∧ i ≤ u - 1 ∧ j = i)
    | 1 => u ≤ i ∧ i ≤ 2 * u - 1 ∧ j = i - u
    | 2 => i = j ∨ (u ≤ i ∧ i ≤ 2 * u ∧ j = u + (i - u + u) % (u + 1))
    | 3 => i < u ∧ j = u + i
    | 4 => (i = 0 ∧ j = 0) ∨ (1 ≤ i ∧ i ≤ u - 1 ∧ j = u - 1 + i)
  let G := c5Blow sz forb'
  have hcf := c5Blow_cliqueFree sz forb'
  have hcard : Fintype.card (Σ p : Fin 5, Fin (sz p)) = 2 * (5 * t + 5) + 1 := by
    rw [Fintype.card_sigma, Fin.sum_univ_five]; simp [sz, u]; omega
  have hpi_ok : ∀ i : ℕ, i < 2 * u + 1 → ¬ forb' 2 i ((i + 1) % (2 * u + 1)) := by
    intro i hi
    simp only [forb', not_or]
    constructor
    · intro h; by_cases hl : i + 1 < 2 * u + 1
      · rw [Nat.mod_eq_of_lt hl] at h; omega
      · have : i = 2 * u := by omega
        rw [this] at h; simp at h
    · rintro ⟨hge, hle, heq⟩
      by_cases hl : i + 1 < 2 * u + 1
      · rw [Nat.mod_eq_of_lt hl] at heq
        by_cases hiu : i = u
        · subst hiu; rw [show u - u + u = u by omega, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [show i - u + u = (i - u - 1) + (u + 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at heq; omega
      · have : i = 2 * u := by omega
        subst this; simp at heq; omega
  have hcard_le_one : ∀ {S : Finset ℕ} {P : ℕ → Prop} (d : DecidablePred P) (c : ℕ),
      (∀ x ∈ S, P x → x = c) → (@Finset.filter _ P d S).card ≤ 1 := fun d c h =>
    le_trans (Finset.card_le_card (t := {c}) fun x hx =>
      Finset.mem_singleton.mpr (h x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)) (Finset.card_singleton _).le
  have hforbL : ∀ (p : Fin 5) (i : ℕ), p ≠ 2 → i < sz p →
      ((Finset.range (sz (p + 1))).filter fun j => forb' p i j).card ≤ 1 := by
    intro p i hp _
    fin_cases p
    · by_cases h0 : i = 0
      · exact hcard_le_one _ 0 (fun j _ hj => by rcases hj with ⟨_, rfl⟩ | ⟨h, _, _⟩ <;> omega)
      · exact hcard_le_one _ i (fun j _ hj => by rcases hj with ⟨h, _⟩ | ⟨_, _, rfl⟩ <;> omega)
    · exact hcard_le_one _ (i - u) (fun j _ hj => hj.2.2)
    · exact (hp rfl).elim
    · exact hcard_le_one _ (u + i) (fun j _ hj => hj.2)
    · by_cases h0 : i = 0
      · exact hcard_le_one _ 0 (fun j _ hj => by rcases hj with ⟨_, rfl⟩ | ⟨h, _, _⟩ <;> omega)
      · exact hcard_le_one _ (u - 1 + i) (fun j _ hj => by rcases hj with ⟨h, _⟩ | ⟨_, _, rfl⟩ <;> omega)
  have hforbR : ∀ (p : Fin 5) (j : ℕ), p ≠ 2 → j < sz (p + 1) →
      ((Finset.range (sz p)).filter fun i => forb' p i j).card ≤ 1 := by
    intro p j hp _
    fin_cases p
    · by_cases h0 : j = 0
      · exact hcard_le_one _ 0 (fun i _ hi => by rcases hi with ⟨rfl, _⟩ | ⟨h, _, he⟩ <;> omega)
      · exact hcard_le_one _ j (fun i _ hi => by rcases hi with ⟨_, h⟩ | ⟨_, _, he⟩ <;> omega)
    · exact hcard_le_one _ (j + u) (fun i _ hi => by omega)
    · exact (hp rfl).elim
    · exact hcard_le_one _ (j - u) (fun i _ hi => by omega)
    · by_cases h0 : j = 0
      · exact hcard_le_one _ 0 (fun i _ hi => by rcases hi with ⟨rfl, _⟩ | ⟨_, _, he⟩ <;> omega)
      · exact hcard_le_one _ (j - (u - 1)) (fun i _ hi => by rcases hi with ⟨_, h⟩ | ⟨_, _, he⟩ <;> omega)
  have hdeg_eq : ∀ (p : Fin 5) (i : Fin (sz p)),
      deg G ⟨p, i⟩ = if p = 0 ∧ i.1 = 0 then 4 * t + 2 else 4 * t + 3 := by
    intro p i
    rw [c5Blow_deg]
    have hdeg_add : ∀ {S1 S2 : Finset ℕ} {P1 P2 : ℕ → Prop}
        (i1 : DecidablePred (fun x => ¬ P1 x)) (i2 : DecidablePred (fun x => ¬ P2 x)),
        (@Finset.filter _ _ i1 S1).card + (@Finset.filter _ _ i2 S2).card =
          S1.card + S2.card -
            ((@Finset.filter _ _ (Classical.decPred P1) S1).card +
             (@Finset.filter _ _ (Classical.decPred P2) S2).card) := by
      intro S1 S2 P1 P2 i1 i2
      have ha : (@Finset.filter _ _ i1 S1).card + (@Finset.filter _ _ (Classical.decPred P1) S1).card = S1.card := by
        rw [add_comm]; convert Finset.card_filter_add_card_filter_not (s := S1) (p := P1) using 2
      have hb : (@Finset.filter _ _ i2 S2).card + (@Finset.filter _ _ (Classical.decPred P2) S2).card = S2.card := by
        rw [add_comm]; convert Finset.card_filter_add_card_filter_not (s := S2) (p := P2) using 2
      omega
    have hpair_eq : ∀ {S : Finset ℕ} {P : ℕ → Prop} (inst : DecidablePred P) (a b : ℕ),
        a ∈ S → b ∈ S → a ≠ b → (∀ x ∈ S, P x ↔ x = a ∨ x = b) → (@Finset.filter _ _ inst S).card = 2 := by
      intro S P inst a b ha hb hne hiff
      have : @Finset.filter _ _ inst S = {a, b} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hp⟩ => (hiff x hx).mp hp, fun h => h.elim (fun he => he ▸ ⟨ha, (hiff a ha).mpr (Or.inl rfl)⟩) (fun he => he ▸ ⟨hb, (hiff b hb).mpr (Or.inr rfl)⟩)⟩
      rw [this, Finset.card_pair hne]
    have hsing_eq : ∀ {S : Finset ℕ} {P : ℕ → Prop} (inst : DecidablePred P) (a : ℕ),
        a ∈ S → (∀ x ∈ S, P x ↔ x = a) → (@Finset.filter _ _ inst S).card = 1 := by
      intro S P inst a ha hiff
      have : @Finset.filter _ _ inst S = {a} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hp⟩ => (hiff x hx).mp hp, fun he => he ▸ ⟨ha, (hiff a ha).mpr rfl⟩⟩
      rw [this, Finset.card_singleton]
    have hempty_eq : ∀ {S : Finset ℕ} {P : ℕ → Prop} (inst : DecidablePred P),
        (∀ x ∈ S, ¬ P x) → (@Finset.filter _ _ inst S).card = 0 := by
      intro S P inst hno
      have : @Finset.filter _ _ inst S = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun ⟨hx, hp⟩ => hno x hx hp
      rw [this, Finset.card_empty]
    have hsz0 : sz 0 = 2 * u - 1 := rfl
    have hsz1 : sz 1 = 2 * u := rfl
    have hsz2 : sz 2 = 2 * u + 1 := rfl
    have hsz3 : sz 3 = 2 * u + 1 := rfl
    have hsz4 : sz 4 = 2 * u := rfl
    have hu_eq : u = t + 1 := rfl
    have h5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    have h_aux : ∀ (iv : ℕ), iv < sz p →
        ((Finset.range (sz (p + 1))).filter fun j => ¬ forb' p iv j).card +
        ((Finset.range (sz (p - 1))).filter fun j => ¬ forb' (p - 1) j iv).card =
          if p = 0 ∧ iv = 0 then 4 * t + 2 else 4 * t + 3 := by
      intro iv hi
      rcases h5 p with rfl | rfl | rfl | rfl | rfl
      · have hi0 : iv < 2 * u - 1 := by simpa [sz] using hi
        rw [hdeg_add, Finset.card_range, Finset.card_range, show (0 : Fin 5) + 1 = 1 by decide, show (0 : Fin 5) - 1 = 4 by decide]
        by_cases h0 : iv = 0
        · rw [hsing_eq (Classical.decPred _) 0 (Finset.mem_range.mpr (by rw [hsz1]; omega)) (by intro x _; simp [forb', h0]),
              hsing_eq (Classical.decPred _) 0 (Finset.mem_range.mpr (by rw [hsz4]; omega)) (by intro x _; simp [forb', h0]; omega)]
          simp only [h0, and_self, ↓reduceIte, hsz1, hsz4]; omega
        · by_cases hle : iv ≤ u - 1
          · rw [hsing_eq (Classical.decPred _) iv (Finset.mem_range.mpr (by rw [hsz1]; omega)) (by intro x _; simp [forb', h0, hle]; omega),
                hempty_eq (Classical.decPred _) (by intro x _; simp [forb', h0]; omega)]
            simp only [h0, and_false, ↓reduceIte, hsz1, hsz4]; omega
          · rw [hempty_eq (Classical.decPred _) (by intro x _; simp [forb', h0, hle]),
                hsing_eq (Classical.decPred _) (iv - (u - 1)) (Finset.mem_range.mpr (by rw [hsz4]; omega)) (by intro x _; simp [forb', h0]; omega)]
            simp only [h0, and_false, ↓reduceIte, hsz1, hsz4]; omega
      · have hi1 : iv < 2 * u := by simpa [sz] using hi
        rw [hdeg_add, Finset.card_range, Finset.card_range, show (1 : Fin 5) + 1 = 2 by decide, show (1 : Fin 5) - 1 = 0 by decide]
        by_cases hlt : iv < u
        · rw [hempty_eq (Classical.decPred _) (by intro x _; simp [forb']; omega),
              hsing_eq (Classical.decPred _) iv (Finset.mem_range.mpr (by rw [hsz0]; omega)) (by intro x _; simp [forb']; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte, hsz2, hsz0]; omega
        · rw [hsing_eq (Classical.decPred _) (iv - u) (Finset.mem_range.mpr (by rw [hsz2]; omega)) (by intro x _; simp [forb']; omega),
              hempty_eq (Classical.decPred _) (by intro x _; simp [forb']; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte, hsz2, hsz0]; omega
      · have hi2 : iv < 2 * u + 1 := by simpa [sz] using hi
        rw [hdeg_add, Finset.card_range, Finset.card_range, show (2 : Fin 5) + 1 = 3 by decide, show (2 : Fin 5) - 1 = 1 by decide]
        by_cases hlt : iv < u
        · rw [hsing_eq (Classical.decPred _) iv (Finset.mem_range.mpr (by rw [hsz3]; omega)) (by intro x _; simp [forb']; omega),
              hsing_eq (Classical.decPred _) (iv + u) (Finset.mem_range.mpr (by rw [hsz1]; omega)) (by intro x _; simp [forb']; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte, hsz3, hsz1]; omega
        · let b := u + (iv - u + u) % (u + 1)
          have hb_lt : b < sz 3 := by dsimp [b]; rw [hsz3]; have := Nat.mod_lt (iv - u + u) (show 0 < u + 1 by omega); omega
          have hne : iv ≠ b := by
            intro h; dsimp only [b] at h
            have hmod : (iv - u + u) % (u + 1) = iv - u := by omega
            by_cases h0 : iv = u
            · rw [h0, show u - u + u = u by omega, Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [show iv - u + u = (iv - u - 1) + (u + 1) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hmod; omega
          rw [hpair_eq (Classical.decPred _) iv b
                (Finset.mem_range.mpr (by rw [hsz3]; omega)) (Finset.mem_range.mpr hb_lt) hne
                (by intro x _; dsimp [forb', b]; omega),
              hempty_eq (Classical.decPred _) (by intro x _; simp [forb']; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte, hsz3, hsz1]; omega
      · have hi3 : iv < 2 * u + 1 := by simpa [sz] using hi
        rw [hdeg_add, Finset.card_range, Finset.card_range, show (3 : Fin 5) + 1 = 4 by decide, show (3 : Fin 5) - 1 = 2 by decide]
        by_cases hlt : iv < u
        · rw [hsing_eq (Classical.decPred _) (u + iv) (Finset.mem_range.mpr (by rw [hsz4]; omega)) (by intro x _; simp [forb', hlt]),
              hsing_eq (Classical.decPred _) iv (Finset.mem_range.mpr (by rw [hsz2]; omega)) (by
                intro x hx; simp only [Finset.mem_range] at hx; dsimp only [forb']
                constructor
                · rintro (rfl | ⟨hge, _, he⟩)
                  · rfl
                  · omega
                · intro h; exact Or.inl h)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte, hsz4, hsz2]; omega
        · let a := u + (iv - u + 1) % (u + 1)
          have ha_lt : a < sz 2 := by dsimp [a]; rw [hsz2]; have := Nat.mod_lt (iv - u + 1) (show 0 < u + 1 by omega); omega
          have hne : iv ≠ a := by
            intro h; dsimp only [a] at h
            by_cases hm : iv < 2 * u
            · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
            · have h2u : iv = 2 * u := by omega
              rw [h2u] at h; rw [show 2 * u - u + 1 = u + 1 by omega, Nat.mod_self] at h; omega
          rw [hempty_eq (Classical.decPred _) (by intro x _; simp [forb', hlt]),
              hpair_eq (Classical.decPred _) iv a
                (Finset.mem_range.mpr (by rw [hsz2]; omega)) (Finset.mem_range.mpr ha_lt) hne
                (by intro x hx; simp only [Finset.mem_range] at hx; change (x = iv ∨ (u ≤ x ∧ x ≤ 2 * u ∧ iv = u + (x - u + u) % (u + 1))) ↔ x = iv ∨ x = a
                    constructor
                    · rintro (rfl | ⟨hge, hle, he⟩)
                      · exact Or.inl rfl
                      · right; dsimp only [a]
                        by_cases hx1 : x = u
                        · rw [hx1, show u - u + u = u by omega, Nat.mod_eq_of_lt (by omega)] at he
                          have h2u : iv = 2 * u := by omega
                          rw [h2u, hx1, show 2 * u - u + 1 = u + 1 by omega, Nat.mod_self]
                        · rw [show x - u + u = (x - u - 1) + (u + 1) by omega, Nat.add_mod_right,
                            Nat.mod_eq_of_lt (by omega)] at he
                          have : iv - u + 1 = x - u := by omega
                          rw [this, Nat.mod_eq_of_lt (by omega)]; omega
                    · rintro (rfl | rfl)
                      · exact Or.inl rfl
                      · right; refine ⟨by dsimp [a]; omega, by dsimp [a]; have := Nat.mod_lt (iv - u + 1) (show 0 < u + 1 by omega); omega, ?_⟩
                        dsimp only [a]; rw [Nat.add_sub_cancel_left]
                        by_cases hm : iv < 2 * u
                        · have hm' : iv - u + 1 < u + 1 := by omega
                          rw [Nat.mod_eq_of_lt hm', show (iv - u + 1) + u = (iv - u) + (u + 1) by omega,
                            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                        · have h2u : iv = 2 * u := by omega
                          rw [h2u, show 2 * u - u + 1 = u + 1 by omega, Nat.mod_self,
                            Nat.zero_add, Nat.mod_eq_of_lt (show u < u + 1 by omega)]; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte, hsz4, hsz2]; omega
      · have hi4 : iv < 2 * u := by simpa [sz] using hi
        rw [hdeg_add, Finset.card_range, Finset.card_range, show (4 : Fin 5) + 1 = 0 by decide, show (4 : Fin 5) - 1 = 3 by decide]
        by_cases hlt : iv < u
        · rw [hsing_eq (Classical.decPred _) (if iv = 0 then 0 else u - 1 + iv) (Finset.mem_range.mpr (by rw [hsz0]; split_ifs <;> omega))
                (by intro x _; by_cases h0 : iv = 0 <;> simp [forb', h0, hlt] <;> omega),
              hempty_eq (Classical.decPred _) (by intro x _; simp [forb']; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte, hsz0, hsz3]; omega
        · rw [hempty_eq (Classical.decPred _) (by intro x _; simp [forb']; omega),
              hsing_eq (Classical.decPred _) (iv - u) (Finset.mem_range.mpr (by rw [hsz3]; omega)) (by intro x _; simp [forb']; omega)]
          simp only [Fin.reduceEq, false_and, ↓reduceIte, hsz0, hsz3]; omega
    convert h_aux i.1 i.2 using 2
  have hreg : IsAlmostReg G (4 * t + 3) := by
    have hodd : ¬ Even (4 * t + 3) := by rintro ⟨k, hk⟩; omega
    simp only [IsAlmostReg, hodd, ↓reduceIte]
    refine ⟨⟨0, ⟨0, by simp [sz]; omega⟩⟩, ?_, ?_⟩
    · change deg G _ = 4 * t + 2; rw [hdeg_eq]; simp
    · rintro ⟨p, i⟩ hne
      change deg G _ = 4 * t + 3; rw [hdeg_eq]
      have : ¬ (p = 0 ∧ i.1 = 0) := by rintro ⟨rfl, hi0⟩; apply hne; exact congrArg (Sigma.mk 0) (Fin.ext hi0)
      simp [this]
  have hfc : IsFactorCritical G := by
    rintro ⟨p0, i0⟩
    let m : Fin 5 → ℕ := match p0 with
      | 0 => ![u - 1, u + 1, u, u + 1, u - 1]
      | 1 => ![u - 1, u, u + 1, u, u]
      | 2 => ![u, u, u, u + 1, u - 1]
      | 3 => ![u - 1, u + 1, u, u, u]
      | 4 => ![u, u, u + 1, u, u - 1]
    have hsum : ∀ p : Fin 5, m (p - 1) + m p = sz p - (if p = p0 then 1 else 0) := by
      intro p; fin_cases p0 <;> fin_cases p <;> simp [m, sz] <;> omega
    let drop : Fin 5 → Finset ℕ := fun p =>
      (Finset.range (sz p)).filter (fun i => ¬ (p = p0 ∧ i = i0.1))
    have hdc : ∀ p, (drop p).card = sz p - (if p = p0 then 1 else 0) := by
      intro p; by_cases hp : p = p0
      · have : drop p = (Finset.range (sz p)).erase i0.1 := by ext i; simp [drop, hp, and_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_range.mpr (hp ▸ i0.2)), Finset.card_range]; simp [hp]
      · have : drop p = Finset.range (sz p) := by ext i; simp [drop, hp]
        rw [this, Finset.card_range]; simp [hp]
    let pi : ℕ → ℕ := fun i => (i + 1) % (2 * u + 1)
    have hpi_inj : Set.InjOn pi (Finset.range (2 * u + 1)) := by
      intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      simp only [pi] at h
      by_cases ha' : a + 1 < 2 * u + 1 <;> by_cases hb' : b + 1 < 2 * u + 1
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
      · rw [Nat.mod_eq_of_lt ha', show b + 1 = 2 * u + 1 by omega, Nat.mod_self] at h; omega
      · rw [Nat.mod_eq_of_lt hb', show a + 1 = 2 * u + 1 by omega, Nat.mod_self] at h; omega
      · omega
    let good2 : Finset ℕ := (drop 2).filter fun i => pi i ∈ drop 3
    have hgood2_c : m 2 ≤ good2.card := by
      have hbad : (drop 2 \ good2).card ≤ 1 := by
        have hsub : drop 2 \ good2 ⊆ (Finset.range (2 * u + 1)).filter (fun i => pi i ∉ drop 3) := by
          intro i hi; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hi
          exact Finset.mem_filter.mpr ⟨by simpa [sz] using (Finset.mem_filter.mp h1).1, fun hm => h2 (Finset.mem_filter.mpr ⟨h1, hm⟩)⟩
        have hmiss : ((Finset.range (2 * u + 1)).filter (fun i => pi i ∉ drop 3)).card ≤ 1 := by
          by_cases hp3 : p0 = 3
          · have hsub2 : (Finset.range (2 * u + 1)).filter (fun i => pi i ∉ drop 3) ⊆
                {if i0.1 = 0 then 2 * u else i0.1 - 1} := by
              intro i hi; obtain ⟨hr, hnd⟩ := Finset.mem_filter.mp hi
              have hi_lt := Finset.mem_range.mp hr
              have hpi_lt : pi i < 2 * u + 1 := Nat.mod_lt _ (by omega)
              have heq : pi i = i0.1 := by
                by_contra hne; exact hnd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [sz] using hpi_lt), fun ⟨_, he⟩ => hne he⟩)
              rw [Finset.mem_singleton]
              by_cases h0 : i0.1 = 0
              · simp only [h0, ↓reduceIte]
                by_cases hl : i + 1 < 2 * u + 1
                · simp only [pi, Nat.mod_eq_of_lt hl] at heq; omega
                · omega
              · simp only [h0, ↓reduceIte]
                by_cases hl : i + 1 < 2 * u + 1
                · simp only [pi, Nat.mod_eq_of_lt hl] at heq; omega
                · simp only [pi, show i + 1 = 2 * u + 1 by omega, Nat.mod_self] at heq; omega
            exact le_trans (Finset.card_le_card hsub2) (by simp)
          · have : (Finset.range (2 * u + 1)).filter (fun i => pi i ∉ drop 3) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, hnd⟩; apply hnd
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
                have hlt := Nat.mod_lt (i + 1) (show 0 < 2 * u + 1 by omega)
                simpa [sz, pi] using hlt), fun ⟨hp, _⟩ => hp3 hp.symm⟩
            rw [this, Finset.card_empty]; omega
        exact le_trans (Finset.card_le_card hsub) hmiss
      have htot := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => pi i ∈ drop 3) (drop 2))
      change (drop 2 \ good2).card + good2.card = (drop 2).card at htot
      have hd2 := hdc 2; have hm2 : m 2 ≤ 2 * u - 1 := by fin_cases p0 <;> simp [m] <;> omega
      rw [hd2] at htot; simp [sz] at htot; split_ifs at htot <;> omega
    obtain ⟨R2, hR2_g, hR2_c⟩ := Finset.exists_subset_card_eq hgood2_c
    have hR2_sub : R2 ⊆ drop 2 := hR2_g.trans (Finset.filter_subset _ _)
    let L3 : Finset ℕ := R2.image pi
    have hL3_sub : L3 ⊆ drop 3 := fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp (hR2_g hi)).2
    have hL3_c : L3.card = m 2 := by
      rw [Finset.card_image_of_injOn (hpi_inj.mono (fun i hi => by simpa [sz] using (Finset.mem_filter.mp (hR2_sub hi)).1)), hR2_c]
    by_cases hsmall : u = 2 ∧ p0 = 0
    · obtain ⟨hu2, hp0_0⟩ := hsmall; subst hp0_0
      have hd0_c : (drop 0).card = 2 := by rw [hdc 0]; simp [sz, hu2]
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < (drop 0).card)
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb0, hd0_c]; omega : 0 < ((drop 0).erase b0).card)
      have ha0_mem : a0 ∈ drop 0 := (Finset.mem_erase.mp ha0).2
      have hba_ne : b0 ≠ a0 := (Finset.mem_erase.mp ha0).1.symm
      have h3_d1 : 3 ∈ drop 1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [sz]; omega), by simp⟩
      have h3_d4 : 3 ∈ drop 4 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [sz]; omega), by simp⟩
      let L : Fin 5 → Finset ℕ := fun p => match p with
        | 0 => {b0} | 1 => {3} | 2 => drop 2 \ R2 | 3 => L3 | 4 => drop 4 \ {3}
      let R : Fin 5 → Finset ℕ := fun p => match p with
        | 0 => {a0} | 1 => drop 1 \ {3} | 2 => R2 | 3 => drop 3 \ L3 | 4 => {3}
      refine c5Blow_pm_of_split ⟨0, i0⟩ L R ?_ ?_ ?_ ?_ ?_
      · intro p x hx; fin_cases p
        · simp [L] at hx; subst hx; exact hb0
        · simp [L] at hx; subst hx; exact h3_d1
        · exact (Finset.mem_sdiff.mp hx).1
        · exact hL3_sub hx
        · exact (Finset.mem_sdiff.mp hx).1
      · intro p x hx; fin_cases p
        · simp [R] at hx; subst hx; exact ha0_mem
        · exact (Finset.mem_sdiff.mp hx).1
        · exact hR2_sub hx
        · exact (Finset.mem_sdiff.mp hx).1
        · simp [R] at hx; subst hx; exact h3_d4
      · intro p
        have h5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
        rcases h5 p with rfl | rfl | rfl | rfl | rfl
        · simp [L, R, hba_ne]
        · exact Finset.disjoint_sdiff
        · exact Finset.sdiff_disjoint
        · exact Finset.disjoint_sdiff
        · exact Finset.sdiff_disjoint
      · intro p i hi hnot
        have hmem : i ∈ drop p := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hnot⟩
        fin_cases p
        · have : drop 0 = {b0, a0} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hb0 (Finset.singleton_subset_iff.mpr ha0_mem))
            (by rw [hd0_c, Finset.card_pair hba_ne])).symm
          change i ∈ drop 0 at hmem
          rw [this] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl <;> [exact Or.inl (by simp [L]); exact Or.inr (by simp [R])]
        · by_cases h : i = 3 <;> [exact Or.inl (by simp [L, h]); exact Or.inr (Finset.mem_sdiff.mpr ⟨hmem, by simp [h]⟩)]
        · by_cases h : i ∈ R2 <;> [exact Or.inr h; exact Or.inl (Finset.mem_sdiff.mpr ⟨hmem, h⟩)]
        · by_cases h : i ∈ L3 <;> [exact Or.inl h; exact Or.inr (Finset.mem_sdiff.mpr ⟨hmem, h⟩)]
        · by_cases h : i = 3 <;> [exact Or.inr (by simp [R, h]); exact Or.inl (Finset.mem_sdiff.mpr ⟨hmem, by simp [h]⟩)]
      · intro p
        have h5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
        rcases h5 p with rfl | rfl | rfl | rfl | rfl
        · refine ⟨Equiv.mk
            (fun _ => ⟨3, by simp [L]⟩)
            (fun _ => ⟨a0, by simp [R]⟩)
            (fun ⟨z, hz⟩ => Subtype.ext (by simp [R] at hz; exact hz.symm))
            (fun ⟨z, hz⟩ => Subtype.ext (by simp [L] at hz; exact hz.symm)),
            fun ⟨x, hx⟩ => by
              have hx' : x = a0 := by simp [R] at hx; exact hx
              have ha0_lt : a0 < 3 := by
                have := (Finset.mem_filter.mp ha0_mem).1; rw [Finset.mem_range] at this; simp [sz, hu2] at this; exact this
              change ¬ forb' 0 x 3; rw [hx']; simp [forb', hu2]; omega⟩
        · have hc1 : (R 1).card = 3 := by
            change (drop 1 \ {3}).card = 3
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h3_d1), hdc 1]; simp [sz, hu2]
          have hc2 : (L 2).card = 3 := by
            change (drop 2 \ R2).card = 3
            rw [Finset.card_sdiff_of_subset hR2_sub, hR2_c, hdc 2]; simp [m, sz, hu2]
          refine finset_pm_miss_le_one (hc1.trans hc2.symm) (by change 2 ≤ (R 1).card; omega) ?_ ?_
          · intro i hi
            refine le_trans (Finset.card_le_card fun x hx => by
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨((Finset.sdiff_subset).trans (Finset.filter_subset _ _)) hx.1, hx.2⟩)
              (hforbL 1 i (by decide) (by simpa [sz] using (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1))
          · intro j hj
            refine le_trans (Finset.card_le_card fun x hx => by
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨((Finset.sdiff_subset).trans (Finset.filter_subset _ _)) hx.1, hx.2⟩)
              (hforbR 1 j (by decide) (by simpa [sz] using (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1))
        · refine ⟨{
            toFun := fun x => ⟨pi x.1, Finset.mem_image_of_mem pi x.2⟩
            invFun := fun y => ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
            left_inv := fun x => Subtype.ext (hpi_inj
              (by simpa [sz] using (Finset.mem_filter.mp (hR2_sub (Finset.mem_image.mp (Finset.mem_image_of_mem pi x.2)).choose_spec.1)).1)
              (by simpa [sz] using (Finset.mem_filter.mp (hR2_sub x.2)).1)
              (Finset.mem_image.mp (Finset.mem_image_of_mem pi x.2)).choose_spec.2)
            right_inv := fun y => Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2
          }, fun x => hpi_ok x.1 (by simpa [sz] using (Finset.mem_filter.mp (hR2_sub x.2)).1)⟩
        · have hc1 : (R 3).card = 3 := by
            change (drop 3 \ L3).card = 3
            rw [Finset.card_sdiff_of_subset hL3_sub, hL3_c, hdc 3]; simp [m, sz, hu2]
          have hc2 : (L 4).card = 3 := by
            change (drop 4 \ {3}).card = 3
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h3_d4), hdc 4]; simp [sz, hu2]
          refine finset_pm_miss_le_one (hc1.trans hc2.symm) (by change 2 ≤ (R 3).card; omega) ?_ ?_
          · intro i hi
            refine le_trans (Finset.card_le_card fun x hx => by
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨((Finset.sdiff_subset).trans (Finset.filter_subset _ _)) hx.1, hx.2⟩)
              (hforbL 3 i (by decide) (by simpa [sz] using (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1))
          · intro j hj
            refine le_trans (Finset.card_le_card fun x hx => by
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨((Finset.sdiff_subset).trans (Finset.filter_subset _ _)) hx.1, hx.2⟩)
              (hforbR 3 j (by decide) (by simpa [sz] using (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1))
        · refine ⟨Equiv.mk
            (fun _ => ⟨b0, by simp [L]⟩)
            (fun _ => ⟨3, by simp [R]⟩)
            (fun ⟨z, hz⟩ => Subtype.ext (by simp [R] at hz; exact hz.symm))
            (fun ⟨z, hz⟩ => Subtype.ext (by simp [L] at hz; exact hz.symm)),
            fun ⟨x, hx⟩ => by
              have hx' : x = 3 := by simp [R] at hx; exact hx
              subst hx'
              change ¬ forb' 4 3 b0; simp [forb', hu2]⟩
    · let y1 : ℕ := if p0 = 1 ∧ i0.1 = 0 then 1 else 0
      let x4 : ℕ := if p0 = 4 ∧ i0.1 = 3 then 2 else 3
      have hy1_d1 : u = 2 → (p0 = 1 ∨ p0 = 3) → y1 ∈ drop 1 := fun hu2 _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [sz, y1]; split_ifs <;> omega), by
          rintro ⟨hp, he⟩; dsimp [y1] at he; split_ifs at he with h1
          · have h2 : i0.1 = 1 := he.symm; rw [h1.2] at h2; exact absurd h2 (by decide)
          · exact h1 ⟨hp.symm, he.symm⟩⟩
      have hx2_d0 : u = 2 → (p0 = 1 ∨ p0 = 3) → 2 ∈ drop 0 := fun hu2 hp13 =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [sz]; omega), by rintro ⟨hp, _⟩; rcases hp13 with rfl | rfl <;> exact absurd hp (by decide)⟩
      have hx4_d4 : u = 2 → (p0 = 2 ∨ p0 = 4) → x4 ∈ drop 4 := fun hu2 _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [sz, x4]; split_ifs <;> omega), by
          rintro ⟨hp, he⟩; dsimp [x4] at he; split_ifs at he with h1
          · have h2 : i0.1 = 2 := he.symm; rw [h1.2] at h2; exact absurd h2 (by decide)
          · exact h1 ⟨hp.symm, he.symm⟩⟩
      have hy0_d0 : u = 2 → (p0 = 2 ∨ p0 = 4) → 0 ∈ drop 0 := fun hu2 hp24 =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [sz]; omega), by rintro ⟨hp, _⟩; rcases hp24 with rfl | rfl <;> exact absurd hp (by decide)⟩
      have hsp_pair : ∀ p : Fin 5, ∃ Lp Rp : Finset ℕ, Disjoint Lp Rp ∧ Lp ∪ Rp = drop p ∧
          Lp.card = m (p - 1) ∧ Rp.card = m p ∧ (p = 2 → Rp = R2) ∧ (p = 3 → Lp = L3) ∧
          (u = 2 → (p0 = 1 ∨ p0 = 3) → (p = 0 → Rp = {2}) ∧ (p = 1 → Lp = {y1})) ∧
          (u = 2 → (p0 = 2 ∨ p0 = 4) → (p = 4 → Rp = {x4}) ∧ (p = 0 → Lp = {0})) := by
        intro p
        by_cases hp2 : p = 2
        · subst hp2; refine ⟨drop 2 \ R2, R2, Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hR2_sub, ?_, hR2_c, fun _ => rfl, by simp, fun _ _ => ⟨by simp, by simp⟩, fun _ _ => ⟨by simp, by simp⟩⟩
          rw [Finset.card_sdiff_of_subset hR2_sub, hR2_c, hdc 2, ← hsum 2]; simp
        · by_cases hp3 : p = 3
          · subst hp3; refine ⟨L3, drop 3 \ L3, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hL3_sub, hL3_c, ?_, by simp, fun _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ => ⟨by simp, by simp⟩⟩
            rw [Finset.card_sdiff_of_subset hL3_sub, hL3_c, hdc 3, ← hsum 3]; simp
          · by_cases h13p0 : u = 2 ∧ (p0 = 1 ∨ p0 = 3) ∧ p = 0
            · obtain ⟨hu2, hp13, rfl⟩ := h13p0
              have hm0 : m 0 = 1 := by rcases hp13 with rfl | rfl <;> simp [m, hu2]
              refine ⟨drop 0 \ {2}, {2}, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr (hx2_d0 hu2 hp13)),
                ?_, by simp [hm0], by simp, by simp, fun _ _ => ⟨fun _ => rfl, by simp⟩,
                fun _ h24 => by rcases hp13 with hp' | hp' <;> rcases h24 with hq' | hq' <;> rw [hp'] at hq' <;> exact absurd hq' (by decide)⟩
              rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hx2_d0 hu2 hp13)), Finset.card_singleton, hdc 0]
              rcases hp13 with rfl | rfl <;> simp [m, sz, hu2]
            · by_cases h13p1 : u = 2 ∧ (p0 = 1 ∨ p0 = 3) ∧ p = 1
              · obtain ⟨hu2, hp13, rfl⟩ := h13p1
                have hm0 : m 0 = 1 := by rcases hp13 with rfl | rfl <;> simp [m, hu2]
                refine ⟨{y1}, drop 1 \ {y1}, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hy1_d1 hu2 hp13)),
                  by simp [hm0], ?_, by simp, by simp, fun _ _ => ⟨by simp, fun _ => rfl⟩,
                  fun _ h24 => by rcases hp13 with hp' | hp' <;> rcases h24 with hq' | hq' <;> rw [hp'] at hq' <;> exact absurd hq' (by decide)⟩
                rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hy1_d1 hu2 hp13)), Finset.card_singleton, hdc 1]
                rcases hp13 with rfl | rfl <;> simp [m, sz, hu2]
              · by_cases h24p4 : u = 2 ∧ (p0 = 2 ∨ p0 = 4) ∧ p = 4
                · obtain ⟨hu2, hp24, rfl⟩ := h24p4
                  have hm4 : m 4 = 1 := by rcases hp24 with rfl | rfl <;> simp [m, hu2]
                  refine ⟨drop 4 \ {x4}, {x4}, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr (hx4_d4 hu2 hp24)),
                    ?_, by simp [hm4], by simp, by simp,
                    fun _ h13 => by rcases hp24 with hp' | hp' <;> rcases h13 with hq' | hq' <;> rw [hp'] at hq' <;> exact absurd hq' (by decide),
                    fun _ _ => ⟨fun _ => rfl, by simp⟩⟩
                  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hx4_d4 hu2 hp24)), Finset.card_singleton, hdc 4]
                  rcases hp24 with rfl | rfl <;> simp [m, sz, hu2]
                · by_cases h24p0 : u = 2 ∧ (p0 = 2 ∨ p0 = 4) ∧ p = 0
                  · obtain ⟨hu2, hp24, rfl⟩ := h24p0
                    have hm4 : m 4 = 1 := by rcases hp24 with rfl | rfl <;> simp [m, hu2]
                    refine ⟨{0}, drop 0 \ {0}, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hy0_d0 hu2 hp24)),
                      by rw [show (0 : Fin 5) - 1 = 4 by decide]; simp [hm4], ?_, by simp, by simp,
                      fun _ h13 => by rcases hp24 with hp' | hp' <;> rcases h13 with hq' | hq' <;> rw [hp'] at hq' <;> exact absurd hq' (by decide),
                      fun _ _ => ⟨by simp, fun _ => rfl⟩⟩
                    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hy0_d0 hu2 hp24)), Finset.card_singleton, hdc 0]
                    rcases hp24 with rfl | rfl <;> simp [m, sz, hu2]
                  · obtain ⟨Lp, hLp, hLc⟩ := Finset.exists_subset_card_eq (s := drop p) (n := m (p - 1)) (by rw [hdc p, ← hsum p]; omega)
                    exact ⟨Lp, drop p \ Lp, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLp, hLc,
                      by rw [Finset.card_sdiff_of_subset hLp, hLc, hdc p, ← hsum p]; omega,
                      fun h => (hp2 h).elim, fun h => (hp3 h).elim,
                      fun h1 h2 => ⟨fun h3 => (h13p0 ⟨h1, h2, h3⟩).elim, fun h3 => (h13p1 ⟨h1, h2, h3⟩).elim⟩,
                      fun h1 h2 => ⟨fun h3 => (h24p4 ⟨h1, h2, h3⟩).elim, fun h3 => (h24p0 ⟨h1, h2, h3⟩).elim⟩⟩
      let L : Fin 5 → Finset ℕ := fun p => (hsp_pair p).choose
      let R : Fin 5 → Finset ℕ := fun p => (hsp_pair p).choose_spec.choose
      refine c5Blow_pm_of_split ⟨p0, i0⟩ L R
        (fun p x hx => by
          have := (hsp_pair p).choose_spec.choose_spec.2.1
          change x ∈ drop p; rw [← this]; exact Finset.mem_union_left _ hx)
        (fun p x hx => by
          have := (hsp_pair p).choose_spec.choose_spec.2.1
          change x ∈ drop p; rw [← this]; exact Finset.mem_union_right _ hx)
        (fun p => (hsp_pair p).choose_spec.choose_spec.1)
        (fun p i hi hnot => Finset.mem_union.mp ((hsp_pair p).choose_spec.choose_spec.2.1.symm ▸
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hnot⟩))
        (fun p => ?_)
      have hce : (R p).card = (L (p + 1)).card := by
        rw [(hsp_pair p).choose_spec.choose_spec.2.2.2.1,
          (hsp_pair (p + 1)).choose_spec.choose_spec.2.2.1]; simp [add_sub_cancel_right]
      by_cases hp2 : p = 2
      · subst hp2
        have hReq : R 2 = R2 := (hsp_pair 2).choose_spec.choose_spec.2.2.2.2.1 rfl
        have hLeq : L 3 = L3 := (hsp_pair 3).choose_spec.choose_spec.2.2.2.2.2.1 rfl
        rw [hReq, hLeq]
        refine ⟨{
          toFun := fun x => ⟨pi x.1, Finset.mem_image_of_mem pi x.2⟩
          invFun := fun y => ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
          left_inv := fun x => Subtype.ext (hpi_inj
            (by simpa [sz] using (Finset.mem_filter.mp (hR2_sub (Finset.mem_image.mp (Finset.mem_image_of_mem pi x.2)).choose_spec.1)).1)
            (by simpa [sz] using (Finset.mem_filter.mp (hR2_sub x.2)).1)
            (Finset.mem_image.mp (Finset.mem_image_of_mem pi x.2)).choose_spec.2)
          right_inv := fun y => Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2
        }, fun x => hpi_ok x.1 (by simpa [sz] using (Finset.mem_filter.mp (hR2_sub x.2)).1)⟩
      · by_cases h13e : u = 2 ∧ (p0 = 1 ∨ p0 = 3) ∧ p = 0
        · obtain ⟨hu2, hp13, rfl⟩ := h13e
          have hReq : R 0 = {2} := ((hsp_pair 0).choose_spec.choose_spec.2.2.2.2.2.2.1 hu2 hp13).1 rfl
          have hLeq : L (0 + 1) = {y1} := ((hsp_pair 1).choose_spec.choose_spec.2.2.2.2.2.2.1 hu2 hp13).2 rfl
          refine ⟨Equiv.mk
            (fun _ => ⟨y1, hLeq ▸ Finset.mem_singleton_self y1⟩)
            (fun _ => ⟨2, hReq ▸ Finset.mem_singleton_self 2⟩)
            (fun ⟨z, hz⟩ => Subtype.ext (by rw [hReq] at hz; simp at hz; exact hz.symm))
            (fun ⟨z, hz⟩ => Subtype.ext (by rw [hLeq] at hz; simp at hz; exact hz.symm)),
            fun ⟨z, hz⟩ => by
              have hz' : z = 2 := by rw [hReq] at hz; simp at hz; exact hz
              subst hz'; simp [forb', hu2]⟩
        · by_cases h24e : u = 2 ∧ (p0 = 2 ∨ p0 = 4) ∧ p = 4
          · obtain ⟨hu2, hp24, rfl⟩ := h24e
            have hReq : R 4 = {x4} := ((hsp_pair 4).choose_spec.choose_spec.2.2.2.2.2.2.2 hu2 hp24).1 rfl
            have hLeq : L (4 + 1) = {0} := ((hsp_pair 0).choose_spec.choose_spec.2.2.2.2.2.2.2 hu2 hp24).2 rfl
            refine ⟨Equiv.mk
              (fun _ => ⟨0, hLeq ▸ Finset.mem_singleton_self 0⟩)
              (fun _ => ⟨x4, hReq ▸ Finset.mem_singleton_self x4⟩)
              (fun ⟨z, hz⟩ => Subtype.ext (by rw [hReq] at hz; simp at hz; exact hz.symm))
              (fun ⟨z, hz⟩ => Subtype.ext (by rw [hLeq] at hz; simp at hz; exact hz.symm)),
              fun ⟨z, hz⟩ => by
                have hz' : z = x4 := by rw [hReq] at hz; simp at hz; exact hz
                change ¬ forb' 4 z 0; rw [hz']; dsimp only [forb', x4]; split_ifs <;> simp [hu2]⟩
          · have hge2 : 2 ≤ (R p).card := by
              rw [(hsp_pair p).choose_spec.choose_spec.2.2.2.1]
              by_cases hu3 : 3 ≤ u
              · have h5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
                rcases h5 p0 with rfl | rfl | rfl | rfl | rfl <;>
                  rcases h5 p with rfl | rfl | rfl | rfl | rfl <;> simp [m] <;> omega
              · have hu2 : u = 2 := by omega
                have hne0 : p0 ≠ 0 := fun h => hsmall ⟨hu2, h⟩
                have h5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
                rcases h5 p0 with rfl | rfl | rfl | rfl | rfl
                · exact (hne0 rfl).elim
                · rcases h5 p with rfl | rfl | rfl | rfl | rfl <;> (try exact (hp2 rfl).elim) <;> (try exact (h13e ⟨hu2, Or.inl rfl, rfl⟩).elim) <;> simp [m, hu2]
                · rcases h5 p with rfl | rfl | rfl | rfl | rfl <;> (try exact (hp2 rfl).elim) <;> (try exact (h24e ⟨hu2, Or.inl rfl, rfl⟩).elim) <;> simp [m, hu2]
                · rcases h5 p with rfl | rfl | rfl | rfl | rfl <;> (try exact (hp2 rfl).elim) <;> (try exact (h13e ⟨hu2, Or.inr rfl, rfl⟩).elim) <;> simp [m, hu2]
                · rcases h5 p with rfl | rfl | rfl | rfl | rfl <;> (try exact (hp2 rfl).elim) <;> (try exact (h24e ⟨hu2, Or.inr rfl, rfl⟩).elim) <;> simp [m, hu2]
            refine finset_pm_miss_le_one hce hge2 ?_ ?_
            · intro i hi
              have hsubR : R p ⊆ Finset.range (sz p) :=
                ((hsp_pair p).choose_spec.choose_spec.2.1 ▸ Finset.subset_union_right).trans (Finset.filter_subset _ _)
              have hsubL : L (p + 1) ⊆ Finset.range (sz (p + 1)) :=
                ((hsp_pair (p + 1)).choose_spec.choose_spec.2.1 ▸ Finset.subset_union_left).trans (Finset.filter_subset _ _)
              exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsubL))
                (hforbL p i hp2 (Finset.mem_range.mp (hsubR hi)))
            · intro j hj
              have hsubR : R p ⊆ Finset.range (sz p) :=
                ((hsp_pair p).choose_spec.choose_spec.2.1 ▸ Finset.subset_union_right).trans (Finset.filter_subset _ _)
              have hsubL : L (p + 1) ⊆ Finset.range (sz (p + 1)) :=
                ((hsp_pair (p + 1)).choose_spec.choose_spec.2.1 ▸ Finset.subset_union_left).trans (Finset.filter_subset _ _)
              exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsubR))
                (hforbR p j hp2 (Finset.mem_range.mp (hsubL hj)))
  haveI : Nonempty (Σ p : Fin 5, Fin (sz p)) := ⟨⟨0, ⟨0, by dsimp only [sz]; omega⟩⟩⟩
  exact exists_Z_fin_of_iso hcf hfc hreg hcard

/-- Explicit `M_5` on `Fin 13` (12 vertices of degree 5, vertex 0 of degree 4,
triangle-free, factor-critical) witnessing `Z 5 ≤ 6`. -/
private def m5AdjB : Fin 13 → Fin 13 → Bool
  | 0, 2 | 0, 8 | 0, 11 | 0, 12 => true
  | 1, 3 | 1, 4 | 1, 6 | 1, 7 | 1, 8 => true
  | 2, 0 | 2, 3 | 2, 5 | 2, 6 | 2, 10 => true
  | 3, 1 | 3, 2 | 3, 9 | 3, 11 | 3, 12 => true
  | 4, 1 | 4, 5 | 4, 9 | 4, 10 | 4, 11 => true
  | 5, 2 | 5, 4 | 5, 7 | 5, 8 | 5, 12 => true
  | 6, 1 | 6, 2 | 6, 9 | 6, 11 | 6, 12 => true
  | 7, 1 | 7, 5 | 7, 9 | 7, 10 | 7, 11 => true
  | 8, 0 | 8, 1 | 8, 5 | 8, 9 | 8, 10 => true
  | 9, 3 | 9, 4 | 9, 6 | 9, 7 | 9, 8 => true
  | 10, 2 | 10, 4 | 10, 7 | 10, 8 | 10, 12 => true
  | 11, 0 | 11, 3 | 11, 4 | 11, 6 | 11, 7 => true
  | 12, 0 | 12, 3 | 12, 5 | 12, 6 | 12, 10 => true
  | _, _ => false

private def m5Graph : SimpleGraph (Fin 13) where
  Adj u v := m5AdjB u v = true
  symm := ⟨fun u v => by revert u v; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

private def m5Partner : Fin 13 → Fin 13 → Option (Fin 13)
  | 0, 1 => some 3 | 0, 3 => some 1 | 0, 2 => some 5 | 0, 5 => some 2 | 0, 4 => some 9 | 0, 9 => some 4
  | 0, 6 => some 12 | 0, 12 => some 6 | 0, 7 => some 11 | 0, 11 => some 7 | 0, 8 => some 10 | 0, 10 => some 8
  | 1, 0 => some 2 | 1, 2 => some 0 | 1, 3 => some 9 | 1, 9 => some 3 | 1, 4 => some 5 | 1, 5 => some 4
  | 1, 6 => some 12 | 1, 12 => some 6 | 1, 7 => some 11 | 1, 11 => some 7 | 1, 8 => some 10 | 1, 10 => some 8
  | 2, 0 => some 8 | 2, 8 => some 0 | 2, 1 => some 3 | 2, 3 => some 1 | 2, 4 => some 5 | 2, 5 => some 4
  | 2, 6 => some 9 | 2, 9 => some 6 | 2, 7 => some 11 | 2, 11 => some 7 | 2, 10 => some 12 | 2, 12 => some 10
  | 3, 0 => some 2 | 3, 2 => some 0 | 3, 1 => some 4 | 3, 4 => some 1 | 3, 5 => some 7 | 3, 7 => some 5
  | 3, 6 => some 11 | 3, 11 => some 6 | 3, 8 => some 9 | 3, 9 => some 8 | 3, 10 => some 12 | 3, 12 => some 10
  | 4, 0 => some 2 | 4, 2 => some 0 | 4, 1 => some 3 | 4, 3 => some 1 | 4, 5 => some 7 | 4, 7 => some 5
  | 4, 6 => some 11 | 4, 11 => some 6 | 4, 8 => some 9 | 4, 9 => some 8 | 4, 10 => some 12 | 4, 12 => some 10
  | 5, 0 => some 2 | 5, 2 => some 0 | 5, 1 => some 3 | 5, 3 => some 1 | 5, 4 => some 9 | 5, 9 => some 4
  | 5, 6 => some 12 | 5, 12 => some 6 | 5, 7 => some 11 | 5, 11 => some 7 | 5, 8 => some 10 | 5, 10 => some 8
  | 6, 0 => some 2 | 6, 2 => some 0 | 6, 1 => some 3 | 6, 3 => some 1 | 6, 4 => some 5 | 6, 5 => some 4
  | 6, 7 => some 11 | 6, 11 => some 7 | 6, 8 => some 9 | 6, 9 => some 8 | 6, 10 => some 12 | 6, 12 => some 10
  | 7, 0 => some 2 | 7, 2 => some 0 | 7, 1 => some 3 | 7, 3 => some 1 | 7, 4 => some 5 | 7, 5 => some 4
  | 7, 6 => some 11 | 7, 11 => some 6 | 7, 8 => some 9 | 7, 9 => some 8 | 7, 10 => some 12 | 7, 12 => some 10
  | 8, 0 => some 2 | 8, 2 => some 0 | 8, 1 => some 3 | 8, 3 => some 1 | 8, 4 => some 5 | 8, 5 => some 4
  | 8, 6 => some 9 | 8, 9 => some 6 | 8, 7 => some 11 | 8, 11 => some 7 | 8, 10 => some 12 | 8, 12 => some 10
  | 9, 0 => some 2 | 9, 2 => some 0 | 9, 1 => some 3 | 9, 3 => some 1 | 9, 4 => some 5 | 9, 5 => some 4
  | 9, 6 => some 12 | 9, 12 => some 6 | 9, 7 => some 11 | 9, 11 => some 7 | 9, 8 => some 10 | 9, 10 => some 8
  | 10, 0 => some 2 | 10, 2 => some 0 | 10, 1 => some 3 | 10, 3 => some 1 | 10, 4 => some 5 | 10, 5 => some 4
  | 10, 6 => some 12 | 10, 12 => some 6 | 10, 7 => some 11 | 10, 11 => some 7 | 10, 8 => some 9 | 10, 9 => some 8
  | 11, 0 => some 2 | 11, 2 => some 0 | 11, 1 => some 3 | 11, 3 => some 1 | 11, 4 => some 5 | 11, 5 => some 4
  | 11, 6 => some 12 | 11, 12 => some 6 | 11, 7 => some 9 | 11, 9 => some 7 | 11, 8 => some 10 | 11, 10 => some 8
  | 12, 0 => some 2 | 12, 2 => some 0 | 12, 1 => some 3 | 12, 3 => some 1 | 12, 4 => some 5 | 12, 5 => some 4
  | 12, 6 => some 9 | 12, 9 => some 6 | 12, 7 => some 11 | 12, 11 => some 7 | 12, 8 => some 10 | 12, 10 => some 8
  | _, _ => none

private lemma exists_Z_5 :
    ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ IsFactorCritical G ∧ IsAlmostReg G 5 ∧ matchNum G = 6 := by
  have hcf : m5Graph.CliqueFree 3 := by
    have hno : ∀ a b c : Fin 13, m5AdjB a b = true → m5AdjB b c = true → m5AdjB a c = true → False := by decide
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    exact hno a b c (hs.1 (by simp) (by simp) hab) (hs.1 (by simp) (by simp) hbc) (hs.1 (by simp) (by simp) hac)
  have hfc : IsFactorCritical m5Graph := by
    have hadj : ∀ v a b : Fin 13, m5Partner v a = some b → m5AdjB a b = true := by decide
    have hsym : ∀ v a b : Fin 13, m5Partner v a = some b → m5Partner v b = some a := by decide
    have hdom : ∀ v a : Fin 13, (m5Partner v a).isSome = true ↔ a ≠ v := by decide
    intro v
    refine ⟨matchingOfInv m5Graph (m5Partner v) (hadj v) (hsym v),
      matchingOfInv_isMatching m5Graph (m5Partner v) (hadj v) (hsym v), ?_⟩
    ext a; simp only [matchingOfInv, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact hdom v a
  have hdeg : ∀ v : Fin 13, deg m5Graph v = if v = 0 then 4 else 5 := by
    have hcnt : ∀ v : Fin 13, (Finset.univ.filter fun w : Fin 13 => m5AdjB v w = true).card = if v = 0 then 4 else 5 := by decide
    intro v; rw [deg_eq_degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    have hfe : (Finset.univ.filter fun w : Fin 13 => m5Graph.Adj v w) =
        (Finset.univ.filter fun w : Fin 13 => m5AdjB v w = true) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    have hc : (Finset.univ.filter fun w : Fin 13 => m5Graph.Adj v w).card =
        (Finset.univ.filter fun w : Fin 13 => m5AdjB v w = true).card := by
      convert congrArg Finset.card hfe using 2
    exact hc.trans (hcnt v)
  have hreg : IsAlmostReg m5Graph 5 := by
    have hodd : ¬ Even 5 := by decide
    simp only [IsAlmostReg, hodd, ↓reduceIte]
    exact ⟨0, by change deg m5Graph 0 = 5 - 1; rw [hdeg 0]; simp,
      fun u hu => by change deg m5Graph u = 5; rw [hdeg u]; simp [hu]⟩
  have hnu : matchNum m5Graph = 6 := by
    have := card_of_isFactorCritical hfc; rw [Fintype.card_fin] at this; omega
  exact ⟨13, by omega, m5Graph, hcf, hfc, hreg, hnu⟩

private lemma Z_set_nonempty (d : ℕ) (hd : 2 ≤ d) :
    {ν : ℕ | ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ IsFactorCritical G ∧ IsAlmostReg G d ∧ matchNum G = ν}.Nonempty := by
  by_cases hd3 : d = 3
  · subst hd3; obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_Z_3; exact ⟨3, n, hn, G, h1, h2, h3, h4⟩
  · by_cases hd5 : d = 5
    · subst hd5; obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_Z_5; exact ⟨6, n, hn, G, h1, h2, h3, h4⟩
    · by_cases hmod0 : d % 4 = 0
      · obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_B_4t (d / 4) (by omega)
        exact ⟨_, n, hn, G, h1, h2, by rwa [show 4 * (d / 4) = d by omega] at h3, h4⟩
      · by_cases hmod2 : d % 4 = 2
        · obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_B_4t2 (d / 4)
          exact ⟨_, n, hn, G, h1, h2, by rwa [show 4 * (d / 4) + 2 = d by omega] at h3, h4⟩
        · by_cases hmod1 : d % 4 = 1
          · obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_B_4t1 (d / 4) (by omega)
            exact ⟨_, n, hn, G, h1, h2, by rwa [show 4 * (d / 4) + 1 = d by omega] at h3, h4⟩
          · obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_B_4t3 (d / 4) (by omega)
            exact ⟨_, n, hn, G, h1, h2, by rwa [show 4 * (d / 4) + 3 = d by omega] at h3, h4⟩

private lemma almostReg_edgeCard {n d ν : ℕ} {G : SimpleGraph (Fin n)}
    (hd : 2 ≤ d) (hcard : n = 2 * ν + 1) (hreg : IsAlmostReg G d) :
    G.edgeSet.ncard = d * ν + d / 2 := by
  have hsum := twice_edgeCard_eq_sum_deg G
  unfold IsAlmostReg at hreg; split_ifs at hreg with hev
  · have hs : ∑ v : Fin n, deg G v = n * d := by
      simp_rw [show ∀ v, deg G v = d from hreg]; simp
    rcases hev with ⟨k, hk⟩
    have hd2 : d / 2 = k := by omega
    rw [hs] at hsum
    have hsum' : 2 * G.edgeSet.ncard = (2 * ν + 1) * (2 * k) := by rw [hsum, hcard, hk]; ring
    rw [hd2]
    nlinarith
  · obtain ⟨v0, hv0, ho⟩ := hreg
    have hs : ∑ v : Fin n, deg G v = (n - 1) * d + (d - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
      have h1 : deg G v0 = d - 1 := hv0
      have h2 : ∑ v ∈ Finset.univ.erase v0, deg G v = (n - 1) * d := by
        calc _ = ∑ _v ∈ Finset.univ.erase v0, d := Finset.sum_congr rfl (fun v hv => ho v (Finset.mem_erase.mp hv).1)
          _ = (n - 1) * d := by simp [Finset.card_erase_of_mem]
      omega
    rcases Nat.not_even_iff_odd.mp hev with ⟨k, hk⟩
    have hd2 : d / 2 = k := by omega
    rw [hs] at hsum
    have hsum' : 2 * G.edgeSet.ncard = (2 * ν + 1 - 1) * (2 * k + 1) + (2 * k + 1 - 1) := by
      rw [hsum, hcard, hk]
    rw [hd2]
    have hsub : 2 * ν + 1 - 1 = 2 * ν := by omega
    have hsub2 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub, hsub2] at hsum'
    nlinarith

private lemma exists_C_d (d : ℕ) (hd : 2 ≤ d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      admissibleD G d (Z d) ∧ G.edgeSet.ncard = d * Z d + d / 2 := by
  obtain ⟨n, hn, G, hcf, hfc, hreg, hnu⟩ := Nat.sInf_mem (Z_set_nonempty d hd)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard : n = 2 * Z d + 1 := by
    have := card_of_isFactorCritical hfc; rw [Fintype.card_fin] at this
    exact this.trans (by rw [show matchNum G = Z d from hnu])
  have hdeg_le : ∀ v : Fin n, deg G v ≤ d := by
    intro v; unfold IsAlmostReg at hreg; split_ifs at hreg
    · change {w | G.Adj v w}.ncard ≤ d; rw [hreg v]
    · obtain ⟨v0, hv0, ho⟩ := hreg
      by_cases hv : v = v0
      · rw [hv]; change {w | G.Adj v0 w}.ncard ≤ d; rw [hv0]; omega
      · change {w | G.Adj v w}.ncard ≤ d; rw [ho v hv]
  have hec : G.edgeSet.ncard = d * Z d + d / 2 := almostReg_edgeCard hd hcard hreg
  exact ⟨n, G, ⟨hcf, hdeg_le, (matchNum_le_iff G (Z d)).mp hnu.le⟩, hec⟩

private lemma Z_lower_bounds (d : ℕ) (hd : 2 ≤ d) :
    d ≤ Z d ∧ (4 ≤ d → d + 1 ≤ Z d) ∧
    (Even d → 5 * d / 4 ≤ Z d) ∧ (Odd d → 5 * (d - 1) / 4 ≤ Z d) := by
  obtain ⟨n, hn, G, hcf, hfc, hreg, hnu⟩ := Nat.sInf_mem (Z_set_nonempty d hd)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnu' : matchNum G = Z d := hnu
  have hcard : n = 2 * Z d + 1 := by
    have := card_of_isFactorCritical hfc; rw [Fintype.card_fin, hnu'] at this; exact this
  have hlem31 : G.edgeSet.ncard ≤ 1 + (Z d) ^ 2 := by
    have := factor_critical_tf_edges hcf hfc; rwa [hnu'] at this
  have hec : G.edgeSet.ncard = d * Z d + d / 2 := almostReg_edgeCard hd hcard hreg
  have hZpos : 1 ≤ Z d := by
    have hv0_lt : deg G ⟨0, hn⟩ < n := by
      rw [deg_eq_degree]; simpa [Fintype.card_fin] using G.degree_lt_card_verts ⟨0, hn⟩
    unfold IsAlmostReg at hreg; split_ifs at hreg
    · have := hreg ⟨0, hn⟩; change deg G ⟨0, hn⟩ = d at this; omega
    · obtain ⟨v0, hv0, ho⟩ := hreg
      by_cases h : (⟨0, hn⟩ : Fin n) = v0
      · have := hv0; rw [← h] at this; change deg G ⟨0, hn⟩ = d - 1 at this; omega
      · have := ho ⟨0, hn⟩ h; change deg G ⟨0, hn⟩ = d at this; omega
  have hzd_ge : d ≤ Z d := by
    have hd2_1 : 1 ≤ d / 2 := by omega
    rw [hec] at hlem31
    by_contra hlt; have : Z d ≤ d - 1 := by omega
    nlinarith
  have hzd_ge4 : 4 ≤ d → d + 1 ≤ Z d := fun hd4 => by
    have hd2_2 : 2 ≤ d / 2 := by omega
    rw [hec] at hlem31
    by_contra hlt; have : Z d ≤ d := by omega
    nlinarith
  have hn_gt1 : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨vmin, hmin⟩ := andrasfai_erdos_sos_3 hcf (factor_critical_not_bipartite' hn_gt1 hfc)
  have hcard' : Fintype.card (Fin n) = 2 * Z d + 1 := by rw [Fintype.card_fin, hcard]
  rw [hcard'] at hmin
  have hmin_deg : 2 * (d / 2) ≤ deg G vmin := by
    unfold IsAlmostReg at hreg; split_ifs at hreg with hev
    · have := hreg vmin; change deg G vmin = d at this; omega
    · rcases Nat.not_even_iff_odd.mp hev with ⟨k, hk⟩
      obtain ⟨v0, hv0, ho⟩ := hreg
      by_cases h : vmin = v0
      · rw [h]; unfold deg; rw [hv0]; omega
      · have := ho vmin h; change deg G vmin = d at this; omega
  refine ⟨hzd_ge, hzd_ge4, fun hev => ?_, fun hodd => ?_⟩
  · rcases hev with ⟨k, hk⟩; omega
  · rcases hodd with ⟨k, hk⟩; omega

private lemma Z_all_facts :
    Z 2 = 2 ∧ Z 3 = 3 ∧ Z 4 = 5 ∧ Z 5 = 6 ∧ Z 6 = 7 ∧
    (∀ d : ℕ, 2 ≤ d → Even d → Z d = 5 * d / 4) ∧
    (∀ d : ℕ, 3 ≤ d → Odd d → 5 * (d - 1) / 4 ≤ Z d ∧ Z d ≤ 5 * (d + 1) / 4) := by
  have hev : ∀ d : ℕ, 2 ≤ d → Even d → Z d = 5 * d / 4 := by
    intro d hd he
    have hlo := (Z_lower_bounds d hd).2.2.1 he
    have hhi : Z d ≤ 5 * d / 4 := by
      by_cases h0 : d % 4 = 0
      · obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_B_4t (d / 4) (by omega)
        have hle : Z d ≤ 5 * (d / 4) := Nat.sInf_le
          ⟨n, hn, G, h1, h2, by rwa [show 4 * (d / 4) = d by omega] at h3, h4⟩
        omega
      · obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_B_4t2 (d / 4)
        have h2' : d % 4 = 2 := by rcases he with ⟨k, hk⟩; omega
        have hle : Z d ≤ 5 * (d / 4) + 2 := Nat.sInf_le
          ⟨n, hn, G, h1, h2, by rwa [show 4 * (d / 4) + 2 = d by omega] at h3, h4⟩
        omega
    omega
  have hodd : ∀ d : ℕ, 3 ≤ d → Odd d → 5 * (d - 1) / 4 ≤ Z d ∧ Z d ≤ 5 * (d + 1) / 4 := by
    intro d hd ho
    refine ⟨(Z_lower_bounds d (by omega)).2.2.2 ho, ?_⟩
    by_cases hd3 : d = 3
    · subst hd3; obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_Z_3
      exact le_trans (Nat.sInf_le ⟨n, hn, G, h1, h2, h3, h4⟩) (by omega)
    · by_cases hd5 : d = 5
      · subst hd5; obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_Z_5
        exact le_trans (Nat.sInf_le ⟨n, hn, G, h1, h2, h3, h4⟩) (by omega)
      · by_cases h1m : d % 4 = 1
        · obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_B_4t1 (d / 4) (by omega)
          have hle : Z d ≤ 5 * (d / 4) + 2 := Nat.sInf_le
            ⟨n, hn, G, h1, h2, by rwa [show 4 * (d / 4) + 1 = d by omega] at h3, h4⟩
          omega
        · obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_B_4t3 (d / 4) (by omega)
          have h3m : d % 4 = 3 := by rcases ho with ⟨k, hk⟩; omega
          have hle : Z d ≤ 5 * (d / 4) + 5 := Nat.sInf_le
            ⟨n, hn, G, h1, h2, by rwa [show 4 * (d / 4) + 3 = d by omega] at h3, h4⟩
          omega
  have hZ2 : Z 2 = 2 := by simpa using hev 2 (by omega) (by decide)
  have hZ3 : Z 3 = 3 := by
    have hlo := (Z_lower_bounds 3 (by omega)).1
    obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_Z_3
    have hhi : Z 3 ≤ 3 := Nat.sInf_le ⟨n, hn, G, h1, h2, h3, h4⟩
    omega
  have hZ4 : Z 4 = 5 := by simpa using hev 4 (by omega) (by decide)
  have hZ5 : Z 5 = 6 := by
    have hlo := (Z_lower_bounds 5 (by omega)).2.1 (by omega)
    obtain ⟨n, hn, G, h1, h2, h3, h4⟩ := exists_Z_5
    have hhi : Z 5 ≤ 6 := Nat.sInf_le ⟨n, hn, G, h1, h2, h3, h4⟩
    omega
  have hZ6 : Z 6 = 7 := by simpa using hev 6 (by omega) (by decide)
  exact ⟨hZ2, hZ3, hZ4, hZ5, hZ6, hev, hodd⟩

/-! ## Section 6: Clean component decomposition via `SimpleGraph.induce` -/

/-- Direct upper-bound decomposition: for any `d ≥ 1`, `m`, and finite admissible graph `G`,
there exists a list `comp : List ℕ` with `comp.sum ≤ m`, every `h ∈ comp` either `1` or in
`[d, Z d]` (or `≥ d` when `d = 1`), and `G.edgeSet.ncard ≤ ∑_{h ∈ comp} φ(h)`, where
`φ(1) = d` and `φ(h) = min (1 + h²) (d * h + d / 2)` for `h ≥ d`. -/
private theorem admissible_edge_decomp (d : ℕ) (hd : 1 ≤ d) :
    ∀ (m : ℕ) (V : Type) [Finite V] (G : SimpleGraph V), admissibleD G d m →
      ∃ comp : List ℕ,
        comp.sum ≤ m ∧
        G.edgeSet.ncard ≤ (comp.map fun h =>
          if h = 1 then d else if 2 ≤ d then min (1 + h ^ 2) (d * h + d / 2) else 1 + h ^ 2).sum ∧
        (∀ h ∈ comp, h = 1 ∨ (d ≤ h ∧ (2 ≤ d → h ≤ Z d))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ G hadm
    haveI := Fintype.ofFinite V
    by_cases hm0 : m = 0
    · subst hm0
      have he : G.edgeSet.ncard = 0 := by
        by_contra hne
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hne
        induction e using Sym2.ind with | _ a b =>
          have hbot : (⊥ : G.Subgraph).IsMatching := fun v hv => (Set.notMem_empty v hv).elim
          obtain ⟨M', hM', hc'⟩ := matching_edge_insert hbot (by simpa using he) (Set.notMem_empty a) (Set.notMem_empty b)
          have hle := hadm.2.2 M' hM'
          have hbot0 : (⊥ : G.Subgraph).edgeSet.ncard = 0 := by simp
          rw [hbot0] at hc'; omega
      exact ⟨[], by simp, by simp [he], by simp⟩
    · by_cases hV : Nonempty V
      swap
      · have he : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e _ => by
          induction e using Sym2.ind with | _ a _ => exact hV ⟨a⟩
        exact ⟨[], by simp, by simp [he], by simp⟩
      by_cases hdrop : ∃ x : V, ∀ M : (G.induce ({x}ᶜ : Set V)).Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m - 1
      · obtain ⟨x, hx⟩ := hdrop
        let G' := G.induce ({x}ᶜ : Set V)
        have hG'_cf : G'.CliqueFree 3 := fun s hs => hadm.1 (s.map ⟨Subtype.val, Subtype.val_injective⟩)
          ⟨fun a ha b hb hne => by
            obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
            obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
            exact hs.1 ha' hb' (fun h => hne (by rw [h])), by rw [Finset.card_map]; exact hs.2⟩
        have hG'_deg : ∀ v : ({x}ᶜ : Set V), {w | G'.Adj v w}.ncard ≤ d := fun v => by
          have hsub : Subtype.val '' {w | G'.Adj v w} ⊆ {w | G.Adj v.1 w} := by rintro _ ⟨w, hw, rfl⟩; exact hw
          calc _ = (Subtype.val '' {w | G'.Adj v w}).ncard := (Set.ncard_image_of_injective _ Subtype.val_injective).symm
            _ ≤ {w | G.Adj v.1 w}.ncard := Set.ncard_le_ncard hsub
            _ ≤ d := hadm.2.1 v.1
        obtain ⟨comp', hsum', hec', hmem'⟩ := ih (m - 1) (by omega) _ G' ⟨hG'_cf, hG'_deg, hx⟩
        have hdeg_split : G.edgeSet.ncard ≤ G'.edgeSet.ncard + d := by
          have h1 := twice_edgeCard_eq_sum_deg G
          have h2 := twice_edgeCard_eq_sum_deg G'
          have hsum_deg : ∑ v : V, deg G v ≤ ∑ v : ({x}ᶜ : Set V), deg G' v + 2 * d := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
            have hrest : ∑ v ∈ Finset.univ.erase x, deg G v =
                ∑ v : ({x}ᶜ : Set V), (deg G' v + if G.Adj v.1 x then 1 else 0) := by
              refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨v, hv⟩ _ => ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩)
                (fun v hv => by
                  have hne : v ≠ x := (Finset.mem_erase.mp hv).1
                  unfold deg
                  have himg : Subtype.val '' {w : ({x}ᶜ : Set V) | G'.Adj ⟨v, hne⟩ w} =
                      {w : V | G.Adj v w} \ {x} := by
                    ext w; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_diff,
                      Set.mem_singleton_iff, G', SimpleGraph.induce_adj]
                    exact ⟨fun ⟨⟨w', hw'⟩, ha, he⟩ => he ▸ ⟨ha, hw'⟩, fun ⟨ha, hw'⟩ => ⟨⟨w, hw'⟩, ha, rfl⟩⟩
                  have hc_eq : {w : ({x}ᶜ : Set V) | G'.Adj ⟨v, hne⟩ w}.ncard =
                      ({w : V | G.Adj v w} \ {x}).ncard := by
                    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
                  rw [hc_eq]
                  by_cases hax : G.Adj v x
                  · simp only [hax, ↓reduceIte]
                    have hm : x ∈ {w : V | G.Adj v w} := hax
                    have hdiff := Set.ncard_diff_singleton_of_mem hm
                    have hpos : 1 ≤ {w : V | G.Adj v w}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hm⟩
                    omega
                  · simp only [hax, ↓reduceIte, add_zero]
                    have hnm : x ∉ {w : V | G.Adj v w} := hax
                    rw [Set.diff_singleton_eq_self hnm])
            rw [hrest, Finset.sum_add_distrib]
            have hcnt_x : ∑ v : ({x}ᶜ : Set V), (if G.Adj v.1 x then 1 else 0) = deg G x := by
              rw [deg_eq_degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, ← Finset.card_filter]
              refine Finset.card_bij (fun v _ => v.1)
                (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.symm⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2.ne.symm⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.symm⟩, rfl⟩)
            rw [hcnt_x]; have := hadm.2.1 x; change deg G x ≤ d at this; omega
          omega
        refine ⟨1 :: comp', by simp; omega, ?_, ?_⟩
        · simp only [List.map_cons, ↓reduceIte, List.sum_cons]; omega
        · intro h hh; rcases List.mem_cons.mp hh with rfl | hm
          · exact Or.inl rfl
          · exact hmem' h hm
      · push Not at hdrop
        have hlift : ∀ x : V, ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m ∧ x ∉ M.verts := by
          intro x
          obtain ⟨M, hM, hMc⟩ := hdrop x
          let M0 : G.Subgraph := {
            verts := Subtype.val '' M.verts
            Adj := fun a b => ∃ (ha : a ∈ ({x}ᶜ : Set V)) (hb : b ∈ ({x}ᶜ : Set V)), M.Adj ⟨a, ha⟩ ⟨b, hb⟩
            adj_sub := fun ⟨_, _, h⟩ => M.adj_sub h
            edge_vert := fun ⟨ha, _, h⟩ => ⟨⟨_, ha⟩, M.edge_vert h, rfl⟩
            symm := ⟨fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, M.adj_symm h⟩⟩
          }
          have hM0 : M0.IsMatching := by
            rintro a ⟨⟨a', ha'⟩, haM, rfl⟩
            obtain ⟨⟨w, hw⟩, hwM, hu⟩ := hM haM
            exact ⟨w, ⟨ha', hw, hwM⟩, fun w' ⟨_, hw', h'⟩ => congrArg Subtype.val (hu ⟨w', hw'⟩ h')⟩
          have hvc : M0.verts.ncard = M.verts.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
          have := two_mul_matching_edgeCard M hM
          have := two_mul_matching_edgeCard M0 hM0
          have := hadm.2.2 M0 hM0
          have hx_not : x ∉ M0.verts := by rintro ⟨⟨a, ha⟩, _, he⟩; exact ha he
          exact ⟨M0, hM0, by omega, hx_not⟩
        have hnu_eq : matchNum G = m := by
          apply le_antisymm ((matchNum_le_iff G m).mpr hadm.2.2)
          obtain ⟨x⟩ := hV; obtain ⟨M, hM, hMc, _⟩ := hlift x
          rw [← hMc]; exact matching_card_le_matchNum hM
        have hdel_all : ∀ x : V, ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = matchNum G ∧ x ∉ M.verts := by
          intro x; obtain ⟨M, hM, hMc, hx⟩ := hlift x; exact ⟨M, hM, hMc.trans hnu_eq.symm, hx⟩
        have comp_matchNum_sum : matchNum G = ∑ c' : G.ConnectedComponent, matchNum (G.induce c'.supp) := by
          apply le_antisymm
          · obtain ⟨M, hM, hMc⟩ := exists_max_matching G
            let Mc : ∀ c' : G.ConnectedComponent, (G.induce c'.supp).Subgraph := fun c' => {
              verts := {v : c'.supp | v.1 ∈ M.verts}
              Adj := fun a b => M.Adj a.1 b.1
              adj_sub := fun h => M.adj_sub h
              edge_vert := fun h => M.edge_vert h
              symm := ⟨fun _ _ h => M.adj_symm h⟩
            }
            have hMc_m : ∀ c', (Mc c').IsMatching := by
              intro c' ⟨v, hv⟩ hvM
              obtain ⟨w, hw, hu⟩ := hM hvM
              have hwc : G.connectedComponentMk w = c' := by
                rw [← hv]; exact SimpleGraph.ConnectedComponent.sound (M.adj_sub hw).symm.reachable
              exact ⟨⟨w, hwc⟩, hw, fun ⟨w', _⟩ hw' => Subtype.ext (hu w' hw')⟩
            have hvc : M.verts.ncard = ∑ c' : G.ConnectedComponent, (Mc c').verts.ncard := by
              rw [Set.ncard_eq_toFinset_card']
              have : M.verts.toFinset = Finset.univ.filter fun v : V => v ∈ M.verts := by ext v; simp
              rw [this, Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
              apply Finset.sum_congr rfl; intro c' _
              rw [Set.ncard_eq_toFinset_card']
              refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
                (fun v hv => by simpa [Mc] using (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨v, hvc'⟩ hv => ⟨v, Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Mc] using hv⟩, hvc'⟩, rfl⟩)
            have h1 := two_mul_matching_edgeCard M hM
            have h2 : 2 * ∑ c' : G.ConnectedComponent, (Mc c').edgeSet.ncard =
                ∑ c' : G.ConnectedComponent, (Mc c').verts.ncard := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c' _
              exact two_mul_matching_edgeCard (Mc c') (hMc_m c')
            have hle : ∑ c' : G.ConnectedComponent, (Mc c').edgeSet.ncard ≤
                ∑ c' : G.ConnectedComponent, matchNum (G.induce c'.supp) :=
              Finset.sum_le_sum fun c' _ => matching_card_le_matchNum (hMc_m c')
            omega
          · have hch : ∀ c' : G.ConnectedComponent,
                ∃ M' : (G.induce c'.supp).Subgraph, M'.IsMatching ∧ M'.edgeSet.ncard = matchNum (G.induce c'.supp) :=
              fun c' => exists_max_matching (G.induce c'.supp)
            let Mg : G.Subgraph := {
              verts := {v : V | ∃ hv : v ∈ (G.connectedComponentMk v).supp,
                (⟨v, hv⟩ : (G.connectedComponentMk v).supp) ∈ (hch (G.connectedComponentMk v)).choose.verts}
              Adj := fun a b => ∃ hab : G.connectedComponentMk a = G.connectedComponentMk b,
                (hch (G.connectedComponentMk a)).choose.Adj ⟨a, rfl⟩ ⟨b, hab.symm⟩
              adj_sub := fun ⟨_, h⟩ => (hch _).choose.adj_sub h
              edge_vert := fun ⟨_, h⟩ => ⟨rfl, (hch _).choose.edge_vert h⟩
              symm := ⟨fun a b ⟨hab, h⟩ =>
                let hsym_c : ∀ (c1 c2 : G.ConnectedComponent) (hce : c1 = c2) (u v : V)
                    (hu : u ∈ c1.supp) (hv : v ∈ c1.supp),
                    (hch c1).choose.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
                    (hch c2).choose.Adj ⟨v, hce ▸ hv⟩ ⟨u, hce ▸ hu⟩ :=
                  fun _ _ hce _ _ _ _ hh => by subst hce; exact (hch _).choose.adj_symm hh
                ⟨hab.symm, hsym_c _ _ hab a b rfl hab.symm h⟩⟩
            }
            have hMg_m : Mg.IsMatching := by
              intro a ⟨_, ha⟩
              obtain ⟨⟨w, hw⟩, hwa, hu⟩ := (hch (G.connectedComponentMk a)).choose_spec.1 ha
              refine ⟨w, ⟨hw.symm, hwa⟩, fun w' ⟨hw', hwa'⟩ => ?_⟩
              exact congrArg Subtype.val (hu ⟨w', hw'.symm⟩ hwa')
            have hvc : Mg.verts.ncard = ∑ c' : G.ConnectedComponent, (hch c').choose.verts.ncard := by
              rw [Set.ncard_eq_toFinset_card']
              have : Mg.verts.toFinset = Finset.univ.filter fun v : V => v ∈ Mg.verts := by ext v; simp
              rw [this, Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
              apply Finset.sum_congr rfl; intro c' _
              rw [Set.ncard_eq_toFinset_card']
              have hmem_tr : ∀ (c1 c2 : G.ConnectedComponent) (he : c1 = c2) (v : V) (h1 : v ∈ c1.supp),
                  (⟨v, h1⟩ : c1.supp) ∈ (hch c1).choose.verts ↔
                  (⟨v, he ▸ h1⟩ : c2.supp) ∈ (hch c2).choose.verts :=
                fun _ _ he _ _ => by subst he; rfl
              refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
                (fun v hv => by
                  obtain ⟨_, hmem⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
                  have hc' := (Finset.mem_filter.mp hv).2
                  exact Set.mem_toFinset.mpr ((hmem_tr _ _ hc' v rfl).mp hmem))
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨v, hvc'⟩ hv => ⟨v, Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, (hmem_tr _ _ hvc' v rfl).mpr (Set.mem_toFinset.mp hv)⟩⟩, hvc'⟩, rfl⟩)
            have h1 := two_mul_matching_edgeCard Mg hMg_m
            have h2 : 2 * ∑ c' : G.ConnectedComponent, matchNum (G.induce c'.supp) =
                ∑ c' : G.ConnectedComponent, (hch c').choose.verts.ncard := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c' _
              have hm := two_mul_matching_edgeCard (hch c').choose (hch c').choose_spec.1
              rwa [(hch c').choose_spec.2] at hm
            have hle : Mg.edgeSet.ncard ≤ matchNum G := matching_card_le_matchNum hMg_m
            omega
        have hcomp_fc : ∀ c : G.ConnectedComponent, IsFactorCritical (G.induce c.supp) := by
          intro c; haveI : Nonempty c.supp := c.nonempty_supp.to_subtype
          refine gallai_lemma ?_ ?_
          · constructor
            · rintro ⟨a, ha⟩ ⟨b, hb⟩
              obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
              exact ⟨p.induce c.supp fun z hz => by
                change G.connectedComponentMk z = c
                rw [← ha]; exact SimpleGraph.ConnectedComponent.sound (p.takeUntil z hz).reachable.symm⟩
          · intro ⟨x, _⟩
            obtain ⟨M, hM, hMc, hxM⟩ := hdel_all x
            let Mc : ∀ c' : G.ConnectedComponent, (G.induce c'.supp).Subgraph := fun c' => {
              verts := {v : c'.supp | v.1 ∈ M.verts}
              Adj := fun a b => M.Adj a.1 b.1
              adj_sub := fun h => M.adj_sub h
              edge_vert := fun h => M.edge_vert h
              symm := ⟨fun _ _ h => M.adj_symm h⟩
            }
            have hMc_m : ∀ c', (Mc c').IsMatching := by
              intro c' ⟨v, hv⟩ hvM
              obtain ⟨w, hw, hu⟩ := hM hvM
              have hwc : G.connectedComponentMk w = c' := by
                rw [← hv]; exact SimpleGraph.ConnectedComponent.sound (M.adj_sub hw).symm.reachable
              exact ⟨⟨w, hwc⟩, hw, fun ⟨w', _⟩ hw' => Subtype.ext (hu w' hw')⟩
            have hvc : M.verts.ncard = ∑ c' : G.ConnectedComponent, (Mc c').verts.ncard := by
              rw [Set.ncard_eq_toFinset_card']
              have : M.verts.toFinset = Finset.univ.filter fun v : V => v ∈ M.verts := by ext v; simp
              rw [this, Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
              apply Finset.sum_congr rfl; intro c' _
              rw [Set.ncard_eq_toFinset_card']
              refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
                (fun v hv => by simpa [Mc] using (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨v, hvc'⟩ hv => ⟨v, Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Mc] using hv⟩, hvc'⟩, rfl⟩)
            have hsum_eq : ∑ c' : G.ConnectedComponent, (Mc c').edgeSet.ncard =
                ∑ c' : G.ConnectedComponent, matchNum (G.induce c'.supp) := by
              rw [← comp_matchNum_sum]
              have h1 := two_mul_matching_edgeCard M hM
              have h2 : 2 * ∑ c' : G.ConnectedComponent, (Mc c').edgeSet.ncard =
                  ∑ c' : G.ConnectedComponent, (Mc c').verts.ncard := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c' _
                exact two_mul_matching_edgeCard (Mc c') (hMc_m c')
              omega
            have hle_all : ∀ c', (Mc c').edgeSet.ncard ≤ matchNum (G.induce c'.supp) :=
              fun c' => matching_card_le_matchNum (hMc_m c')
            have heq_c : (Mc c).edgeSet.ncard = matchNum (G.induce c.supp) := by
              by_contra hne
              have hlt := lt_of_le_of_ne (hle_all c) hne
              have hsum_lt := Finset.sum_lt_sum (fun c' _ => hle_all c') ⟨c, Finset.mem_univ c, hlt⟩
              omega
            exact ⟨Mc c, hMc_m c, heq_c, by simpa [Mc] using hxM⟩
        have hcomp_bd : ∀ c : G.ConnectedComponent,
            let h := matchNum (G.induce c.supp)
            (G.induce c.supp).edgeSet.ncard ≤ min (1 + h ^ 2) (d * h + d / 2) := by
          intro c; haveI : Nonempty c.supp := c.nonempty_supp.to_subtype
          have hcf_c : (G.induce c.supp).CliqueFree 3 := fun s hs =>
            hadm.1 (s.map ⟨Subtype.val, Subtype.val_injective⟩)
              ⟨fun a ha b hb hne => by
                obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
                obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
                exact hs.1 ha' hb' (fun h => hne (by rw [h])), by rw [Finset.card_map]; exact hs.2⟩
          have h1 := factor_critical_tf_edges hcf_c (hcomp_fc c)
          have hcard_c := card_of_isFactorCritical (hcomp_fc c)
          have h2 : (G.induce c.supp).edgeSet.ncard ≤ d * matchNum (G.induce c.supp) + d / 2 := by
            have hsum := twice_edgeCard_eq_sum_deg (G.induce c.supp)
            have hle : ∑ v : c.supp, deg (G.induce c.supp) v ≤ Fintype.card c.supp * d := by
              calc _ ≤ ∑ _v : c.supp, d := Finset.sum_le_sum fun v _ => by
                    have hsub : Subtype.val '' {w | (G.induce c.supp).Adj v w} ⊆ {w | G.Adj v.1 w} := by
                      rintro _ ⟨w, hw, rfl⟩; exact hw
                    calc deg (G.induce c.supp) v = (Subtype.val '' {w | (G.induce c.supp).Adj v w}).ncard :=
                          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
                      _ ≤ {w | G.Adj v.1 w}.ncard := Set.ncard_le_ncard hsub
                      _ ≤ d := hadm.2.1 v.1
                _ = Fintype.card c.supp * d := by simp
            rw [hcard_c] at hle
            have h2d : 2 * (d / 2) + 1 ≥ d := by omega
            nlinarith
          exact le_min h1 h2
        have hcd_le : 2 ≤ d → d * Z d + d / 2 ≤ 1 + (Z d) ^ 2 := fun hd2 => by
          obtain ⟨nC', hnC', GC', hcf', hfc', hreg', hnu'⟩ := Nat.sInf_mem (Z_set_nonempty d hd2)
          haveI : Nonempty (Fin nC') := ⟨⟨0, hnC'⟩⟩
          have hnu_eq' : matchNum GC' = Z d := hnu'
          have hcard' : nC' = 2 * Z d + 1 := by
            have := card_of_isFactorCritical hfc'; rwa [Fintype.card_fin, hnu_eq'] at this
          have hlem := factor_critical_tf_edges hcf' hfc'
          rw [hnu_eq'] at hlem
          have hec' := almostReg_edgeCard hd2 hcard' hreg'
          omega
        let comps := (Finset.univ : Finset G.ConnectedComponent).toList
        let expand : G.ConnectedComponent → List ℕ := fun c =>
          let h := matchNum (G.induce c.supp)
          if h < d then List.replicate h 1
          else if 2 ≤ d ∧ Z d < h then Z d :: List.replicate (h - Z d) 1
          else [h]
        let comp := comps.flatMap expand
        refine ⟨comp, ?_, ?_, ?_⟩
        · have hsum_exp : ∀ c, (expand c).sum = matchNum (G.induce c.supp) := by
            intro c; dsimp only [expand]; split_ifs with h1 h2
            · simp
            · simp; omega
            · simp
          have hsum_flat : ∀ l : List G.ConnectedComponent, (l.flatMap expand).sum = (l.map fun c => (expand c).sum).sum := by
            intro l; induction l with | nil => simp | cons a l ih => simp [ih]
          have hsum_c : comp.sum = ∑ c : G.ConnectedComponent, matchNum (G.induce c.supp) := by
            rw [show comp = comps.flatMap expand from rfl, hsum_flat]
            simp_rw [hsum_exp]; simp [comps, Finset.sum_toList]
          rw [hsum_c, ← comp_matchNum_sum, hnu_eq]
        · have hne1_c : ∀ c : G.ConnectedComponent, matchNum (G.induce c.supp) ≠ 1 := by
            intro c hh1
            have hfc3 := hcomp_fc c
            have hcard3 : Fintype.card c.supp = 3 := by
              haveI : Nonempty c.supp := c.nonempty_supp.to_subtype
              have := card_of_isFactorCritical hfc3; omega
            let e3 : Fin 3 ≃ c.supp := (Fintype.equivFinOfCardEq hcard3).symm
            have hadj3 : ∀ a b : Fin 3, a ≠ b → (G.induce c.supp).Adj (e3 a) (e3 b) := by
              intro a b hab
              let k : Fin 3 := ⟨3 - a.1 - b.1, by omega⟩
              obtain ⟨M, hM, hv⟩ := hfc3 (e3 k)
              have hka : a ≠ k := fun he => by
                have hval := congrArg Fin.val he; dsimp only [k] at hval; omega
              have haM : e3 a ∈ M.verts := by
                rw [hv]; exact fun he => hka (e3.injective he)
              obtain ⟨w, hw, _⟩ := hM haM
              have hw_ne_a : w ≠ e3 a := (M.adj_sub hw).ne.symm
              have hw_ne_k : w ≠ e3 k := by have := M.edge_vert hw.symm; rw [hv] at this; exact this
              have hw_eq : w = e3 b := by
                obtain ⟨j, rfl⟩ := e3.surjective w
                have hja : j ≠ a := fun he => hw_ne_a (by rw [he])
                have hjk : j ≠ k := fun he => hw_ne_k (by rw [he])
                have ha2 := a.2; have hb2 := b.2; have hj2 := j.2
                have hne_ab : a.1 ≠ b.1 := fun he => hab (Fin.ext he)
                have hne_ja : j.1 ≠ a.1 := fun he => hja (Fin.ext he)
                have hne_jk : j.1 ≠ 3 - a.1 - b.1 := fun he => hjk (Fin.ext he)
                exact congrArg e3 (Fin.ext (by omega))
              exact hw_eq ▸ M.adj_sub hw
            have hcf_c : (G.induce c.supp).CliqueFree 3 := fun s hs =>
              hadm.1 (s.map ⟨Subtype.val, Subtype.val_injective⟩)
                ⟨fun a ha b hb hne => by
                  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
                  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
                  exact hs.1 ha' hb' (fun he => hne (by rw [he])), by rw [Finset.card_map]; exact hs.2⟩
            exact hcf_c {e3 0, e3 1, e3 2} ⟨fun a ha b hb hne => by
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first | exact (hne rfl).elim | exact hadj3 _ _ (by decide),
              Finset.card_eq_three.mpr ⟨e3 0, e3 1, e3 2,
                fun he => absurd (e3.injective he) (by decide),
                fun he => absurd (e3.injective he) (by decide),
                fun he => absurd (e3.injective he) (by decide), rfl⟩⟩
          have comp_card_sum : G.edgeSet.ncard = ∑ c : G.ConnectedComponent, (G.induce c.supp).edgeSet.ncard := by
            have h1 := twice_edgeCard_eq_sum_deg G
            have h2 : ∑ c : G.ConnectedComponent, 2 * (G.induce c.supp).edgeSet.ncard =
                ∑ c : G.ConnectedComponent, ∑ v : c.supp, deg (G.induce c.supp) v :=
              Finset.sum_congr rfl fun c _ => twice_edgeCard_eq_sum_deg (G.induce c.supp)
            have h3 : ∑ v : V, deg G v = ∑ c : G.ConnectedComponent, ∑ v : c.supp, deg (G.induce c.supp) v := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := G.connectedComponentMk) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨v, hv⟩ _ => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
                (fun v hv => by
                  have hvc : G.connectedComponentMk v = c := (Finset.mem_filter.mp hv).2
                  have himg : Subtype.val '' {w : c.supp | (G.induce c.supp).Adj ⟨v, hvc⟩ w} =
                      {w : V | G.Adj v w} := by
                    ext w; simp only [Set.mem_image, Set.mem_setOf_eq, SimpleGraph.induce_adj]
                    exact ⟨fun ⟨⟨w', _⟩, ha, he⟩ => he ▸ ha, fun ha => ⟨⟨w,
                      (SimpleGraph.ConnectedComponent.sound ha.symm.reachable).trans hvc⟩, ha, rfl⟩⟩
                  unfold deg; rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective])
            rw [← Finset.mul_sum] at h2; omega
          have hbd_exp : ∀ c : G.ConnectedComponent,
              (G.induce c.supp).edgeSet.ncard ≤ ((expand c).map fun h =>
                if h = 1 then d else if 2 ≤ d then min (1 + h ^ 2) (d * h + d / 2) else 1 + h ^ 2).sum := by
            intro c; set h := matchNum (G.induce c.supp)
            have hb := hcomp_bd c
            by_cases hlt : h < d
            · rw [show expand c = List.replicate h 1 by dsimp only [expand]; rw [if_pos hlt]]
              simp only [List.map_replicate, ↓reduceIte, List.sum_replicate, smul_eq_mul]
              by_cases hh0 : h = 0
              · have hcard1 : Fintype.card c.supp = 1 := by
                  haveI : Nonempty c.supp := c.nonempty_supp.to_subtype
                  have := card_of_isFactorCritical (hcomp_fc c); omega
                have he0 : (G.induce c.supp).edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e he => by
                  induction e using Sym2.ind with | _ a b =>
                    have hab : a = b := Fintype.card_le_one_iff.mp hcard1.le a b
                    subst hab; exact (G.induce c.supp).loopless.irrefl a he
                rw [he0, Set.ncard_empty]; exact Nat.zero_le _
              · have hh_ne1 : h ≠ 1 := hne1_c c
                have hh2 : 2 ≤ h := by omega
                have hhd : h ≤ d - 1 := by omega
                have h1h : 1 + h ^ 2 ≤ d * h := by
                  have : h + 1 ≤ d := by omega
                  nlinarith
                have hle1 : (G.induce c.supp).edgeSet.ncard ≤ 1 + h ^ 2 := le_trans hb (min_le_left _ _)
                nlinarith
            · by_cases hgt : 2 ≤ d ∧ Z d < h
              · rw [show expand c = Z d :: List.replicate (h - Z d) 1 by dsimp only [expand]; rw [if_neg hlt, if_pos hgt]]
                obtain ⟨hd2, hZh⟩ := hgt
                have hZ_ne1 : Z d ≠ 1 := by have := (Z_lower_bounds d hd2).1; omega
                simp only [List.map_cons, hZ_ne1, ↓reduceIte, hd2, List.map_replicate, List.sum_cons,
                  List.sum_replicate, smul_eq_mul]
                have hmin_eq : min (1 + (Z d) ^ 2) (d * Z d + d / 2) = d * Z d + d / 2 :=
                  min_eq_right (hcd_le hd2)
                rw [hmin_eq]
                have h2 : (G.induce c.supp).edgeSet.ncard ≤ d * h + d / 2 := le_trans hb (min_le_right _ _)
                have hsplit : h = Z d + (h - Z d) := by omega
                nlinarith
              · rw [show expand c = [h] by dsimp only [expand]; rw [if_neg hlt, if_neg hgt]]
                simp only [List.map_singleton, List.sum_singleton]
                have hh_ne1 : h ≠ 1 := hne1_c c
                rw [if_neg hh_ne1]
                split_ifs
                · exact hb
                · exact le_trans hb (min_le_left _ _)
          let phi := fun h => if h = 1 then d else if 2 ≤ d then min (1 + h ^ 2) (d * h + d / 2) else 1 + h ^ 2
          have hsum_flat : ∀ l : List G.ConnectedComponent,
              ((l.flatMap expand).map phi).sum = (l.map fun c => ((expand c).map phi).sum).sum := by
            intro l; induction l with | nil => simp | cons a l ih => simp [ih]
          rw [comp_card_sum, show comp = comps.flatMap expand from rfl]
          change ∑ c : G.ConnectedComponent, (G.induce c.supp).edgeSet.ncard ≤ ((comps.flatMap expand).map phi).sum
          rw [hsum_flat]
          calc _ ≤ ∑ c : G.ConnectedComponent, ((expand c).map phi).sum := Finset.sum_le_sum fun c _ => hbd_exp c
            _ = _ := by simp [comps, Finset.sum_toList]
        · intro x hx
          simp only [comp, List.mem_flatMap] at hx
          obtain ⟨c, _, hxc⟩ := hx
          dsimp only [expand] at hxc
          split_ifs at hxc with h1 h2
          · exact Or.inl (List.eq_of_mem_replicate hxc)
          · simp only [List.mem_cons] at hxc
            rcases hxc with rfl | hr
            · exact Or.inr ⟨(Z_lower_bounds d h2.1).1, fun _ => le_rfl⟩
            · exact Or.inl (List.eq_of_mem_replicate hr)
          · simp only [List.mem_singleton] at hxc; subst hxc
            refine Or.inr ⟨by omega, fun hd2 => by by_contra hgt; exact h2 ⟨hd2, by omega⟩⟩

/-! ## Section 7: The six main conjuncts -/

/-- Part 1: Parent statement (Theorem 4.1) verbatim. -/
private lemma part1_parent :
    ∀ m : ℕ,
      (∀ (V : Type) [Finite V] (G : SimpleGraph V),
        admissible G m → G.edgeSet.ncard ≤ m) ∧
      ∃ G : SimpleGraph (Fin m × Bool), admissible G m ∧ G.edgeSet.ncard = m := by
  intro m
  constructor
  · intro V _ G hadm
    haveI := Fintype.ofFinite V
    let M : G.Subgraph := {
      verts := {v | ∃ w, G.Adj v w}
      Adj := G.Adj
      adj_sub := id
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => G.adj_symm h⟩
    }
    have hM : M.IsMatching := by
      rintro v ⟨w, hw⟩; exact ⟨w, hw, fun w' hw' => hadm.2.1 v w' w hw' hw⟩
    have heq : M.edgeSet = G.edgeSet := by
      ext e; induction e using Sym2.ind with | _ a b => simp [M]
    rw [← heq]; exact hadm.2.2 M hM
  · let G : SimpleGraph (Fin m × Bool) := {
      Adj := fun a b => a.1 = b.1 ∧ a.2 ≠ b.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h⟩ => h rfl⟩
    }
    have hcf : G.CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
      have h1 := hs.1 (by simp) (by simp) hab
      have h2 := hs.1 (by simp) (by simp) hbc
      have h3 := hs.1 (by simp) (by simp) hac
      rcases a with ⟨ai, ab⟩; rcases b with ⟨bi, bb⟩; rcases c with ⟨ci, cb⟩
      cases ab <;> cases bb <;> cases cb <;> simp_all [G]
    have hdeg : ∀ v a b, G.Adj v a → G.Adj v b → a = b := by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
      ext
      · exact congrArg Fin.val (h1.symm.trans h3)
      · cases x <;> cases y <;> cases z <;> simp_all
    have hmatch : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m := by
      intro M hM
      have := two_mul_matching_edgeCard M hM
      have hv : M.verts.ncard ≤ Fintype.card (Fin m × Bool) := by
        calc M.verts.ncard ≤ (Set.univ : Set _).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = Fintype.card (Fin m × Bool) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      simp at hv; omega
    have hec : G.edgeSet.ncard = m := by
      have hsum := twice_edgeCard_eq_sum_deg G
      have hd1 : ∀ v : Fin m × Bool, deg G v = 1 := by
        rintro ⟨i, b⟩; unfold deg
        have : {w : Fin m × Bool | G.Adj (i, b) w} = {(i, !b)} := by
          ext ⟨j, c⟩
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, G]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, by cases b <;> cases c <;> simp_all⟩,
            fun ⟨h1, h2⟩ => ⟨h1.symm, by subst h2; cases b <;> decide⟩⟩
        rw [this, Set.ncard_singleton]
      simp_rw [hd1] at hsum; simp at hsum; omega
    exact ⟨G, ⟨hcf, hdeg, hmatch⟩, hec⟩

/-- Part 2: Theorem 3.3 (`f_△(d, m) = d * m` for `1 ≤ m < d`). -/
private lemma part2_d_gt_m : ∀ d m : ℕ, 1 ≤ m → m < d → IsMaxEdges d m (d * m) := by
  intro d m hm hmd
  obtain ⟨n, G, hadm, hec⟩ := exists_stars d m
  refine ⟨?_, n, G, hadm, hec⟩
  intro V _ H hH
  obtain ⟨comp, hsum, hbd, hmem⟩ := admissible_edge_decomp d (by omega) m V H hH
  have hall1 : ∀ h ∈ comp, h = 1 := fun h hh => by
    rcases hmem h hh with rfl | ⟨hdh, _⟩
    · rfl
    · have := List.single_le_sum (fun _ _ => Nat.zero_le _) h hh; omega
  calc H.edgeSet.ncard ≤ (comp.map fun h =>
          if h = 1 then d else if 2 ≤ d then min (1 + h ^ 2) (d * h + d / 2) else 1 + h ^ 2).sum := hbd
    _ = (comp.map fun _ => d).sum := by
        congr 1; exact List.map_congr_left fun h hh => by simp [hall1 h hh]
    _ = comp.sum * d := by
        have : ∀ l : List ℕ, (∀ h ∈ l, h = 1) → (l.map fun _ => d).sum = l.sum * d := by
          intro l; induction l with
          | nil => simp
          | cons a l ihl =>
            intro hl; simp only [List.map_cons, List.sum_cons, hl a (by simp),
              ihl (fun x hx => hl x (by simp [hx]))]; ring
        exact this comp hall1
    _ ≤ m * d := Nat.mul_le_mul_right d hsum
    _ = d * m := mul_comm m d

/-- Part 3: Theorem 3.4 (`f_△(1, 1) = 1`, `f_△(d, d) = d^2 + 1` for `d ≥ 2`). -/
private lemma part3_d_eq_m : IsMaxEdges 1 1 1 ∧ ∀ d : ℕ, 2 ≤ d → IsMaxEdges d d (d ^ 2 + 1) := by
  constructor
  · obtain ⟨n, G, hadm, hec⟩ := exists_stars 1 1
    refine ⟨?_, n, G, hadm, by simpa using hec⟩
    intro V _ H hH
    haveI := Fintype.ofFinite V
    let M : H.Subgraph := {
      verts := {v : V | ∃ w, H.Adj v w}
      Adj := H.Adj
      adj_sub := id
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => H.adj_symm h⟩
    }
    have hM : M.IsMatching := by
      rintro v ⟨w, hw⟩
      refine ⟨w, hw, fun w' hw' => ?_⟩
      by_contra hne
      have hsub : ({w, w'} : Set V) ⊆ {u : V | H.Adj v u} := by
        rintro u (rfl | rfl) <;> assumption
      have h2 : 2 ≤ deg H v := by
        unfold deg
        calc 2 = ({w, w'} : Set V).ncard := (Set.ncard_pair (Ne.symm hne)).symm
          _ ≤ {u : V | H.Adj v u}.ncard := Set.ncard_le_ncard hsub
      have := hH.2.1 v; unfold deg at h2; omega
    have heq : M.edgeSet = H.edgeSet := by
      ext e; induction e using Sym2.ind with | _ a b => simp [M]
    rw [← heq]; exact hH.2.2 M hM
  · intro d hd
    have ⟨hcf, hfc, hdeg, hec, hcard⟩ := graphA_props d hd
    haveI : Nonempty (Σ p : Fin 5, Fin (sizesA d p)) := ⟨⟨0, ⟨0, by simp [sizesA]⟩⟩⟩
    have hnu : matchNum (graphA d) = d := by have := card_of_isFactorCritical hfc; omega
    have hadmA : admissibleD (graphA d) d d := ⟨hcf, fun v => by
      rcases v with ⟨p, i⟩; change deg (graphA d) ⟨p, i⟩ ≤ d; rw [hdeg]; fin_cases p <;> simp <;> omega,
      (matchNum_le_iff _ d).mp hnu.le⟩
    refine isMaxEdges_of_fin_witness ?_ (graphA d) hadmA hec
    intro V _ H hH
    obtain ⟨comp, hsum, hbd, hmem⟩ := admissible_edge_decomp d (by omega) d V H hH
    -- Every element is 1 (value d) or ≥ d (value ≤ 1 + h²); with sum ≤ d, either all 1s (≤ d²) or [d] (≤ d²+1)!
    have hle : (comp.map fun h =>
        if h = 1 then d else if 2 ≤ d then min (1 + h ^ 2) (d * h + d / 2) else 1 + h ^ 2).sum ≤ d ^ 2 + 1 := by
      by_cases hex : ∃ h ∈ comp, d ≤ h
      · obtain ⟨h, hh, hdh⟩ := hex
        have hperm := List.perm_cons_erase hh
        have hrest : (comp.erase h).sum = 0 := by
          have hs : h + (comp.erase h).sum = comp.sum := by simpa using hperm.symm.sum_eq
          omega
        have h0 : ∀ y ∈ comp.erase h, y = 0 := fun y hy => by
          have := List.single_le_sum (fun _ _ => Nat.zero_le _) y hy; omega
        have hpos : ∀ y ∈ comp, 0 < y := fun y hy => by
          rcases hmem y hy with rfl | ⟨hdy, _⟩ <;> omega
        have he_nil : comp.erase h = [] := by
          by_contra hne; obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
          have := h0 y hy; have := hpos y (List.mem_of_mem_erase hy); omega
        have hcomp_eq : comp = [h] := by
          have hlen : comp.length = 1 := by
            have := hperm.length_eq; rw [he_nil] at this; simpa using this
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
          simp at hh; rw [hh]
        have hh_eq : h = d := by rw [hcomp_eq] at hsum; simp at hsum; omega
        rw [hcomp_eq, hh_eq]; simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          add_zero, hd, ↓reduceIte, show d ≠ 1 by omega]
        exact le_trans (min_le_left (1 + d ^ 2) (d * d + d / 2)) (by omega)
      · push Not at hex
        have hall1 : ∀ x ∈ comp, x = 1 := fun x hx => by
          rcases hmem x hx with rfl | ⟨hdx, _⟩
          · rfl
          · exact absurd hdx (not_le.mpr (hex x hx))
        have heq_sum : (comp.map fun x =>
            if x = 1 then d else if 2 ≤ d then min (1 + x ^ 2) (d * x + d / 2) else 1 + x ^ 2).sum = comp.sum * d := by
          have : ∀ l : List ℕ, (∀ x ∈ l, x = 1) →
              (l.map fun x => if x = 1 then d else if 2 ≤ d then min (1 + x ^ 2) (d * x + d / 2) else 1 + x ^ 2).sum = l.sum * d := by
            intro l; induction l with
            | nil => simp
            | cons a l ihl =>
              intro hl; have ha := hl a (by simp)
              simp only [List.map_cons, ha, ↓reduceIte, List.sum_cons, ihl (fun x hx => hl x (by simp [hx]))]; ring
          exact this comp hall1
        rw [heq_sum]; nlinarith
    exact le_trans hbd hle

/-- Helper for list upper bound using `φ(h) ≤ d * h + g(h)`. -/
private lemma decomp_sum_le_excess {d : ℕ} (hd : 2 ≤ d) (l : List ℕ)
    (hl : ∀ h ∈ l, h = 1 ∨ (d ≤ h ∧ h ≤ Z d)) :
    (l.map fun h => if h = 1 then d else if 2 ≤ d then min (1 + h ^ 2) (d * h + d / 2) else 1 + h ^ 2).sum ≤
    d * l.sum + (l.map fun h => if h = 1 then 0 else d / 2).sum := by
  induction l with
  | nil => simp
  | cons a l ihl =>
    have ha := hl a (by simp)
    have hr := ihl (fun x hx => hl x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, hd, ↓reduceIte] at hr ⊢
    rcases ha with rfl | ⟨_, _⟩
    · simp only [↓reduceIte, zero_add]; rw [Nat.mul_add, mul_one]; linarith
    · have ha1 : a ≠ 1 := by omega
      simp only [ha1, ↓reduceIte]
      have hmin := min_le_right (1 + a ^ 2) (d * a + d / 2)
      rw [Nat.mul_add]; linarith

/-- Part 5: Theorem 4.7 (`f_△(d, m) = d * m + d / 2` for `d ≥ 2` and `Z d ≤ m < 2 * d`). -/
private lemma part5_5d4 : ∀ d m : ℕ, 2 ≤ d → Z d ≤ m → m < 2 * d → IsMaxEdges d m (d * m + d / 2) := by
  intro d m hd hZm hm2d
  have hw := exists_combine (exists_C_d d hd) (exists_stars d (m - Z d))
  rw [show Z d + (m - Z d) = m by omega,
    show d * Z d + d / 2 + d * (m - Z d) = d * m + d / 2 by
      have hm_eq : m = Z d + (m - Z d) := by omega
      calc d * Z d + d / 2 + d * (m - Z d) = d * (Z d + (m - Z d)) + d / 2 := by ring
        _ = d * m + d / 2 := by rw [← hm_eq]] at hw
  obtain ⟨n, G, hadm, hec⟩ := hw
  refine ⟨?_, n, G, hadm, hec⟩
  intro V _ H hH
  obtain ⟨comp, hsum, hbd, hmem⟩ := admissible_edge_decomp d (by omega) m V H hH
  have hmem' : ∀ h ∈ comp, h = 1 ∨ (d ≤ h ∧ h ≤ Z d) :=
    fun h hh => (hmem h hh).imp id fun ⟨h1, h2⟩ => ⟨h1, h2 hd⟩
  have hcnt : (comp.map fun h => if h = 1 then 0 else d / 2).sum ≤ d / 2 := by
    have hcount_le1 : ∀ l : List ℕ, (∀ h ∈ l, h = 1 ∨ d ≤ h) → l.sum < 2 * d →
        (l.map fun h => if h = 1 then 0 else 1).sum ≤ 1 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        intro hl hs; simp only [List.sum_cons, List.map_cons] at hs ⊢
        rcases hl a (by simp) with rfl | hda
        · simp only [↓reduceIte, zero_add]; exact ihl (fun x hx => hl x (by simp [hx])) (by omega)
        · have ha1 : a ≠ 1 := by omega
          simp only [ha1, ↓reduceIte]
          have hz : (l.map fun h => if h = 1 then 0 else 1).sum = 0 := by
            have : ∀ l' : List ℕ, (∀ h ∈ l', h = 1 ∨ d ≤ h) → l'.sum < d →
                (l'.map fun h => if h = 1 then 0 else 1).sum = 0 := by
              intro l'; induction l' with
              | nil => simp
              | cons b l' ih' =>
                intro hl' hs'; simp only [List.sum_cons, List.map_cons] at hs' ⊢
                rcases hl' b (by simp) with rfl | hdb
                · simp [ih' (fun x hx => hl' x (by simp [hx])) (by omega)]
                · omega
            exact this l (fun x hx => hl x (by simp [hx])) (by omega)
          omega
    have h1 := hcount_le1 comp (fun h hh => (hmem' h hh).imp id And.left) (by omega)
    have hmul : ∀ l : List ℕ, (l.map fun h => if h = 1 then 0 else d / 2).sum =
        (l.map fun h => if h = 1 then 0 else 1).sum * (d / 2) := by
      intro l; induction l with
      | nil => simp
      | cons a l ihl => simp only [List.map_cons, List.sum_cons, ihl]; split_ifs <;> ring
    rw [hmul]; exact (Nat.mul_le_mul_right (d / 2) h1).trans (by rw [one_mul])
  have h1 := decomp_sum_le_excess hd comp hmem'
  nlinarith

/-- Pure arithmetic bound for `d ∈ {4, 5, 6}` excess counting in Theorem 5.1. -/
private lemma d456_exc_bound (d m xd xdp1 q rem k : ℕ)
    (hd : 4 ≤ d) (hq : m = q * (d + 1) + rem) (hrem : rem < d + 1)
    (hk : 2 ≤ k) (hwt : xd * d + xdp1 * (d + 1) ≤ m) (hle : xdp1 ≤ q) :
    xd + xdp1 * k ≤ q * k + (if rem < d then 0 else 1) := by
  let t := q - xdp1
  have hx_rel : xdp1 + t = q := by omega
  by_cases ht0 : t = 0
  · have hxe : xdp1 = q := by omega
    rw [hxe] at hwt ⊢
    split_ifs with hr
    · have hxd0 : xd = 0 := by
        by_contra hne; have h1 : 1 ≤ xd := by omega
        have : q * (d + 1) + d ≤ m := by nlinarith
        omega
      omega
    · have hxd1 : xd ≤ 1 := by
        by_contra hgt; have h2 : 2 ≤ xd := by omega
        have : q * (d + 1) + 2 * d ≤ m := by nlinarith
        omega
      omega
  · have hxd_bd : xd ≤ t * k := by
      have hwt_t : xd * d ≤ t * (d + 1) + rem := by nlinarith
      by_cases ht1eq : t = 1
      · rw [ht1eq] at hwt_t ⊢
        have hle2 : xd * d ≤ 2 * d + 1 := by omega
        have : xd ≤ 2 := by nlinarith
        omega
      · have ht2 : 2 ≤ t := by omega
        have h1 : t * (d + 1) + d ≤ t * (2 * d) := by nlinarith
        have h2 : t * (2 * d) ≤ (t * k) * d := by nlinarith
        have h3 : xd * d ≤ (t * k) * d := by omega
        exact Nat.le_of_mul_le_mul_right h3 (by omega)
    split_ifs <;> nlinarith

/-- Part 6: Theorem 5.1 (`thm:ALL-IN-ONE`), covering `m ≤ d`, `d ≤ 6`, and `Z d ≤ m < 2 d`. -/
private lemma part6_all_in_one :
    ∀ d m : ℕ, 2 ≤ d → 1 ≤ m → (m ≤ d ∨ d ≤ 6 ∨ (Z d ≤ m ∧ m < 2 * d)) →
      let k := m / Z d
      let r := m % Z d
      IsMaxEdges d m
        (if r < d then d * m + k * (d / 2) else d * m + k * (d / 2) + r - d + 1) := by
  have ⟨hZ2, hZ3, hZ4, hZ5, hZ6, _, _⟩ := Z_all_facts
  intro d m hd hm hcase
  dsimp only
  have hZge : d ≤ Z d := (Z_lower_bounds d hd).1
  have hdiv : m = (m / Z d) * Z d + m % Z d := by
    rw [mul_comm]; exact (Nat.div_add_mod m (Z d)).symm
  have hr_lt : m % Z d < Z d := Nat.mod_lt m (by omega)
  by_cases hmd : m < d
  · have hk0 : m / Z d = 0 := Nat.div_eq_of_lt (by omega)
    have hr_eq : m % Z d = m := Nat.mod_eq_of_lt (by omega)
    rw [hk0, hr_eq]; simp only [hmd, ↓reduceIte, zero_mul, add_zero]
    exact part2_d_gt_m d m hm hmd
  · by_cases hmeq : m = d
    · rw [hmeq]
      by_cases hd23 : d = 2 ∨ d = 3
      · rcases hd23 with hd2 | hd3
        · rw [hd2, hZ2]; simpa using part3_d_eq_m.2 2 (by omega)
        · rw [hd3, hZ3]; simpa using part3_d_eq_m.2 3 (by omega)
      · have hZd_gt : d + 1 ≤ Z d := (Z_lower_bounds d hd).2.1 (by omega)
        have hk0 : d / Z d = 0 := Nat.div_eq_of_lt (by omega)
        have hr_eq : d % Z d = d := Nat.mod_eq_of_lt (by omega)
        rw [hk0, hr_eq]; simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero]
        have : d * d + d - d + 1 = d ^ 2 + 1 := by
          have : d * d = d ^ 2 := by ring
          omega
        rw [this]; exact part3_d_eq_m.2 d hd
    · rcases hcase with hle | hd6 | ⟨hZm, hm2d⟩
      · omega
      · -- d ∈ {2, 3, 4, 5, 6} and d < m!
        by_cases hd23 : d = 2 ∨ d = 3
        · -- Z d = d, r < d, f = d * m + (m / d) * (d / 2) = d * m + m / d
          have hZd_eq : Z d = d := by
            rcases hd23 with hd2 | hd3
            · rw [hd2]; exact hZ2
            · rw [hd3]; exact hZ3
          have hdiv2 : d / 2 = 1 := by
            rcases hd23 with hd2 | hd3
            · rw [hd2]
            · rw [hd3]
          have hr_lt_d : m % Z d < d := lt_of_lt_of_eq hr_lt hZd_eq
          simp only [hr_lt_d, ↓reduceIte, hZd_eq, hdiv2, mul_one]
          have hw := exists_combine (exists_copies (m / d) (by simpa [hZd_eq, hdiv2] using exists_C_d d hd))
            (exists_stars d (m % d))
          have hmw : m / d * d + m % d = m := by rw [mul_comm]; exact Nat.div_add_mod m d
          have hew : m / d * (d * d + 1) + d * (m % d) = d * m + m / d := by nlinarith
          rw [hmw, hew] at hw
          obtain ⟨n, G, hadm, hec⟩ := hw
          refine ⟨?_, n, G, hadm, by simpa only [show m % d < d from Nat.mod_lt m (by omega), ↓reduceIte] using hec⟩
          intro V _ H hH
          obtain ⟨comp, hsum, hbd, hmem⟩ := admissible_edge_decomp d (by omega) m V H hH
          have hmem' : ∀ h ∈ comp, h = 1 ∨ (d ≤ h ∧ h ≤ Z d) :=
            fun h hh => (hmem h hh).imp id fun ⟨h1, h2⟩ => ⟨h1, h2 hd⟩
          have h1 := decomp_sum_le_excess hd comp hmem'
          have hcnt : (comp.map fun h => if h = 1 then 0 else d / 2).sum ≤ m / d := by
            have hle_sum : ∀ l : List ℕ, (∀ h ∈ l, h = 1 ∨ d ≤ h) →
                (l.map fun h => if h = 1 then 0 else d).sum ≤ l.sum := by
              intro l; induction l with
              | nil => simp
              | cons a l ihl =>
                intro hl; simp only [List.map_cons, List.sum_cons]
                rcases hl a (by simp) with rfl | hda
                · simp only [↓reduceIte, zero_add]; exact le_trans (ihl fun x hx => hl x (by simp [hx])) (by omega)
                · simp only [show a ≠ 1 by omega, ↓reduceIte]
                  exact add_le_add hda (ihl fun x hx => hl x (by simp [hx]))
            have hmul : ∀ l : List ℕ, (l.map fun h => if h = 1 then 0 else d).sum =
                (l.map fun h => if h = 1 then 0 else d / 2).sum * d := by
              intro l; induction l with
              | nil => simp
              | cons a l ihl => simp only [List.map_cons, List.sum_cons, ihl, hdiv2]; split_ifs <;> ring
            have hbd2 := hle_sum comp (fun h hh => (hmem' h hh).imp id And.left)
            rw [hmul] at hbd2
            have : (comp.map fun h => if h = 1 then 0 else d / 2).sum * d ≤ m := le_trans hbd2 hsum
            exact (Nat.le_div_iff_mul_le (by omega)).mpr this
          have hdm : d * comp.sum ≤ d * m := Nat.mul_le_mul_left d hsum
          rw [if_pos (Nat.mod_lt m (by omega))]
          exact le_trans hbd (le_trans h1 (Nat.add_le_add hdm hcnt))
        · -- d ∈ {4, 5, 6}: Z d = d + 1!
          have hd456 : d = 4 ∨ d = 5 ∨ d = 6 := by omega
          have hZd_eq : Z d = d + 1 := by
            rcases hd456 with hd4 | hd5 | hd6
            · rw [hd4]; exact hZ4
            · rw [hd5]; exact hZ5
            · rw [hd6]; exact hZ6
          have hd2_ge2 : 2 ≤ d / 2 := by omega
          -- Witness: k copies of C_d, plus A_d if r = d, or r copies of d-stars if r < d!
          have hC := exists_C_d d hd
          have hAd : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), admissibleD G d d ∧ G.edgeSet.ncard = d ^ 2 + 1 :=
            (part3_d_eq_m.2 d hd).2
          have hub_d456 : ∀ (V : Type) [Finite V] (H : SimpleGraph V), admissibleD H d m →
              H.edgeSet.ncard ≤ if m % (d + 1) < d then d * m + m / (d + 1) * (d / 2)
                else d * m + m / (d + 1) * (d / 2) + m % (d + 1) - d + 1 := by
            intro V _ H hH
            obtain ⟨comp, hsum, hbd, hmem⟩ := admissible_edge_decomp d (by omega) m V H hH
            have hmem' : ∀ h ∈ comp, h = 1 ∨ h = d ∨ h = d + 1 := fun h hh => by
              rcases hmem h hh with rfl | ⟨h1, h2⟩
              · exact Or.inl rfl
              · have := h2 hd; rw [hZd_eq] at this; omega
            -- Count x_d and x_{d+1}: each h = d gives excess ≤ 1, each h = d+1 gives excess ≤ d/2!
            let phi := fun h => if h = 1 then d else if 2 ≤ d then min (1 + h ^ 2) (d * h + d / 2) else 1 + h ^ 2
            have hlin : ∀ l : List ℕ, (∀ h ∈ l, h = 1 ∨ h = d ∨ h = d + 1) →
                (l.map phi).sum ≤ d * l.sum + (l.map fun h => if h = d then 1 else if h = d + 1 then d / 2 else 0).sum := by
              intro l; induction l with
              | nil => simp
              | cons a l ihl =>
                intro hl; have ha := hl a (by simp); have hr := ihl (fun x hx => hl x (by simp [hx]))
                simp only [List.map_cons, List.sum_cons, phi, hd, ↓reduceIte] at hr ⊢
                rcases ha with ha1 | had | had1
                · rw [ha1]; simp only [show (1 : ℕ) ≠ d by omega, show (1 : ℕ) ≠ d + 1 by omega, ↓reduceIte, zero_add]
                  rw [Nat.mul_add, mul_one]; linarith
                · rw [had]
                  have hmin : min (1 + d ^ 2) (d * d + d / 2) ≤ d * d + 1 :=
                    le_trans (min_le_left (1 + d ^ 2) (d * d + d / 2)) (by nlinarith)
                  simp only [show d ≠ 1 by omega, show d ≠ d + 1 by omega, ↓reduceIte]
                  rw [Nat.mul_add]; linarith
                · rw [had1]
                  have hmin : min (1 + (d + 1) ^ 2) (d * (d + 1) + d / 2) ≤ d * (d + 1) + d / 2 := min_le_right _ _
                  simp only [show d + 1 ≠ 1 by omega, show d + 1 ≠ d by omega, ↓reduceIte]
                  rw [Nat.mul_add] at hmin ⊢; linarith
            have hx_eq : ∀ l : List ℕ, (∀ h ∈ l, h = 1 ∨ h = d ∨ h = d + 1) →
                (l.map fun h => if h = d then d else if h = d + 1 then d + 1 else 0).sum ≤ l.sum := by
              intro l; induction l with
              | nil => simp
              | cons a l ihl =>
                intro hl; have ha := hl a (by simp); have hr := ihl (fun x hx => hl x (by simp [hx]))
                simp only [List.map_cons, List.sum_cons] at hr ⊢
                rcases ha with ha1 | had | had1
                · rw [ha1]; simp only [show (1 : ℕ) ≠ d by omega, show (1 : ℕ) ≠ d + 1 by omega, ↓reduceIte, zero_add]; exact le_trans hr (by omega)
                · rw [had]; simp only [show d ≠ d + 1 by omega, ↓reduceIte]; exact Nat.add_le_add_left hr d
                · rw [had1]; simp only [show d + 1 ≠ d by omega, ↓reduceIte]; exact Nat.add_le_add_left hr (d + 1)
            let xd := (comp.map fun h => if h = d then 1 else 0).sum
            let xdp1 := (comp.map fun h => if h = d + 1 then 1 else 0).sum
            have hlin1 := hlin comp hmem'
            have hsum_exc : (comp.map fun h => if h = d then 1 else if h = d + 1 then d / 2 else 0).sum =
                xd + xdp1 * (d / 2) := by
              have : ∀ l : List ℕ, (l.map fun h => if h = d then 1 else if h = d + 1 then d / 2 else 0).sum =
                  (l.map fun h => if h = d then 1 else 0).sum + (l.map fun h => if h = d + 1 then 1 else 0).sum * (d / 2) := by
                intro l; induction l with
                | nil => simp
                | cons a l ihl =>
                  simp only [List.map_cons, List.sum_cons, ihl]
                  by_cases h1 : a = d <;> by_cases h2 : a = d + 1 <;> simp [h1, h2] <;> ring
              exact this comp
            have hsum_wt : (comp.map fun h => if h = d then d else if h = d + 1 then d + 1 else 0).sum =
                xd * d + xdp1 * (d + 1) := by
              have : ∀ l : List ℕ, (l.map fun h => if h = d then d else if h = d + 1 then d + 1 else 0).sum =
                  (l.map fun h => if h = d then 1 else 0).sum * d + (l.map fun h => if h = d + 1 then 1 else 0).sum * (d + 1) := by
                intro l; induction l with
                | nil => simp
                | cons a l ihl =>
                  simp only [List.map_cons, List.sum_cons, ihl]
                  by_cases h1 : a = d <;> by_cases h2 : a = d + 1 <;> simp [h1, h2] <;> ring
              exact this comp
            have hwt_le : xd * d + xdp1 * (d + 1) ≤ m := by rw [← hsum_wt]; exact le_trans (hx_eq comp hmem') hsum
            have hxdp1_le : xdp1 ≤ m / (d + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            -- Show xd + xdp1 * (d / 2) ≤ (m / (d + 1)) * (d / 2) + (if m % (d + 1) = d then 1 else 0)!
            have hq_eq : m = (m / (d + 1)) * (d + 1) + m % (d + 1) := by rw [mul_comm]; exact (Nat.div_add_mod m (d + 1)).symm
            have hrem_lt : m % (d + 1) < d + 1 := Nat.mod_lt m (by omega)
            have hexc_bd := d456_exc_bound d m xd xdp1 (m / (d + 1)) (m % (d + 1)) (d / 2)
              (by omega) hq_eq hrem_lt hd2_ge2 hwt_le hxdp1_le
            rw [hsum_exc] at hlin1
            have hdm : d * comp.sum ≤ d * m := Nat.mul_le_mul_left d hsum
            split_ifs with hr
            · simp only [hr, ↓reduceIte] at hexc_bd
              exact le_trans hbd (le_trans hlin1 (Nat.add_le_add hdm hexc_bd))
            · have hreq : m % (d + 1) = d := by omega
              simp only [hr, ↓reduceIte] at hexc_bd
              have hstep := le_trans hbd (le_trans hlin1 (Nat.add_le_add hdm hexc_bd))
              rw [hreq]; omega
          rw [hZd_eq]
          by_cases hrl : m % (d + 1) < d
          · simp only [hrl, ↓reduceIte]
            have hw := exists_combine (exists_copies (m / (d + 1)) (by rw [hZd_eq] at hC; exact hC))
              (exists_stars d (m % (d + 1)))
            have hmw : m / (d + 1) * (d + 1) + m % (d + 1) = m := by rw [mul_comm]; exact Nat.div_add_mod m (d + 1)
            have hew : m / (d + 1) * (d * (d + 1) + d / 2) + d * (m % (d + 1)) =
                d * m + m / (d + 1) * (d / 2) := by nlinarith
            rw [hmw, hew] at hw
            obtain ⟨n, G, hadm, hec⟩ := hw
            exact ⟨fun V _ H hH => by simpa [hrl] using hub_d456 V H hH, n, G, hadm, hec⟩
          · have hrem_lt : m % (d + 1) < d + 1 := Nat.mod_lt m (by omega)
            have hreq : m % (d + 1) = d := by omega
            simp only [hrl, ↓reduceIte, hreq]
            have hw := exists_combine (exists_copies (m / (d + 1)) (by rw [hZd_eq] at hC; exact hC)) hAd
            have hmw : m / (d + 1) * (d + 1) + d = m := by
              have := Nat.div_add_mod m (d + 1); rw [hreq] at this; linarith
            have hew : m / (d + 1) * (d * (d + 1) + d / 2) + (d ^ 2 + 1) =
                d * m + m / (d + 1) * (d / 2) + d - d + 1 := by
              calc m / (d + 1) * (d * (d + 1) + d / 2) + (d ^ 2 + 1)
                  = d * (m / (d + 1) * (d + 1) + d) + m / (d + 1) * (d / 2) + 1 := by ring
                _ = d * m + m / (d + 1) * (d / 2) + 1 := by rw [hmw]
                _ = d * m + m / (d + 1) * (d / 2) + d - d + 1 := by omega
            rw [hmw, hew] at hw
            obtain ⟨n, G, hadm, hec⟩ := hw
            exact ⟨fun V _ H hH => by simpa [hrl, hreq] using hub_d456 V H hH, n, G, hadm, by simpa [hrl, hreq] using hec⟩
      · -- Z d ≤ m < 2 * d: k = 1, r = m - Z d < d!
        have hk1 : m / Z d = 1 := by
          apply Nat.div_eq_of_lt_le
          · omega
          · omega
        have hr_eq : m % Z d = m - Z d := by
          have := Nat.div_add_mod m (Z d); rw [hk1] at this; omega
        have hr_lt_d : m % Z d < d := by omega
        rw [hk1, hr_eq]; simp only [show m - Z d < d by omega, ↓reduceIte, one_mul]
        exact part5_5d4 d m hd hZm hm2d

end
end OMA.P_arxiv_2207_02271_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_02271_c2.main :=
  ⟨OMA.P_arxiv_2207_02271_c2.part1_parent,
   OMA.P_arxiv_2207_02271_c2.part2_d_gt_m,
   OMA.P_arxiv_2207_02271_c2.part3_d_eq_m,
   OMA.P_arxiv_2207_02271_c2.Z_all_facts,
   OMA.P_arxiv_2207_02271_c2.part5_5d4,
   OMA.P_arxiv_2207_02271_c2.part6_all_in_one⟩


