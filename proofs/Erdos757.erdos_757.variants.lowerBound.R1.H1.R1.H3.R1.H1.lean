import OMAReductions.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1_H3_R1
import Mathlib

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! The Tutte–Berge formula below is adapted from Juan Pablo Traverso Gianini,
 jtraverso/berge-matching, commit f01d042c071c778fb3f432312356136a92369076,
 Apache-2.0. The incidence counting and dual matching conversion are original.
 Only the existence of a large matching is used here, so the weak duality
 direction of the formula is omitted. -/

namespace BergeMatching
open SimpleGraph

variable {V : Type*}

/-- The number of connected components of odd order of `G − U` (as in Mathlib's
`SimpleGraph.IsTutteViolator`). -/
noncomputable def oddCount (G : SimpleGraph V) (U : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard

/-- The graph `G` with `d` extra universal vertices. -/
private def aug (G : SimpleGraph V) (d : ℕ) := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin d)))ᶜ

private lemma aug_adj_inl_inl {G : SimpleGraph V} {d : ℕ} {a b : V} :
    (aug G d).Adj (.inl a) (.inl b) ↔ G.Adj a b := by
  simp [aug]
  exact ⟨fun h => h.2 h.1,fun h => ⟨h.ne,fun _ => h⟩⟩

/-- The set of vertices of `aug G d` corresponding to `U` together with all new vertices. -/
private def augSet (U : Set V) (d : ℕ) : Set (V ⊕ Fin d) := Sum.inl '' U ∪ Set.range Sum.inr

private lemma ncard_augSet [Finite V] (U : Set V) (d : ℕ) : (augSet U d).ncard = U.ncard + d := by
  rw [augSet, Set.ncard_union_eq (Set.isCompl_range_inl_range_inr.disjoint.mono_left
      (Set.image_subset_range _ _)), Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

private lemma oddCount_aug_augSet (G : SimpleGraph V) (U : Set V) (d : ℕ) :
    oddCount (aug G d) (augSet U d) = oddCount G U := by
  let f : ((⊤ : G.Subgraph).deleteVerts U).verts →
      ((⊤ : (aug G d).Subgraph).deleteVerts (augSet U d)).verts :=
    fun a => ⟨Sum.inl a.1, by simpa [augSet] using a.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x | i, hx⟩
    · exact ⟨⟨x, by simpa [augSet] using hx⟩, rfl⟩
    · simp [augSet] at hx
  let e : ((⊤ : G.Subgraph).deleteVerts U).coe ≃g
      ((⊤ : (aug G d).Subgraph).deleteVerts (augSet U d)).coe :=
    ⟨Equiv.ofBijective f hf, fun {a b} => show (Subgraph.coe _).Adj (f a) (f b) ↔ _ by
      simp [f, augSet, aug_adj_inl_inl]⟩
  unfold oddCount
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (e.connectedComponentEquiv.subtypeEquiv fun c => ?_)).symm
  change Odd _ ↔ Odd _
  rw [Set.ncard_congr' (ConnectedComponent.isoEquivSupp e c)]

lemma card_deleteVerts_add [Finite V] (G : SimpleGraph V) (U : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Nat.card V := by
  have : ((⊤ : G.Subgraph).deleteVerts U).verts = Uᶜ := by ext; simp
  rw [this, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl]

private lemma aug_no_tutteViolator [Finite V] (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ U : Set V, oddCount G U ≤ U.ncard + d) (hpar : Even (Nat.card V + d))
    (W : Set (V ⊕ Fin d)) : ¬ (aug G d).IsTutteViolator W := by
  intro (hW : W.ncard < oddCount (aug G d) W)
  by_cases h : ∀ i, Sum.inr i ∈ W
  · have hWeq : augSet (Sum.inl ⁻¹' W) d = W := by
      ext (a | i) <;> simp [augSet, h]
    have := (oddCount_aug_augSet G (Sum.inl ⁻¹' W) d).trans_le (hd _)
    rw [← ncard_augSet, hWeq] at this
    exact this.not_gt hW
  · push Not at h
    obtain ⟨i, hi⟩ := h
    set H := ((⊤ : (aug G d).Subgraph).deleteVerts W).coe with hH
    change _ < H.oddComponents.ncard at hW
    have hj : (Sum.inr i : V ⊕ Fin d) ∈ ((⊤ : (aug G d).Subgraph).deleteVerts W).verts := by
      simpa using hi
    have hconn (x) : H.Reachable x ⟨_, hj⟩ := by
      obtain ⟨x, hx⟩ := x
      obtain rfl | hxi := eq_or_ne x (Sum.inr i)
      · rfl
      · refine Adj.reachable ⟨hx, hj, ?_⟩
        change (aug G d).Adj x _
        rcases x <;> simp_all [aug]
    have : Subsingleton H.ConnectedComponent :=
      Preconnected.subsingleton_connectedComponent fun x y => (hconn x).trans (hconn y).symm
    have := Set.ncard_le_one_of_subsingleton H.oddComponents
    have hodd : Odd H.oddComponents.ncard := by
      rw [show H.oddComponents.ncard = 1 by omega]; exact odd_one
    have h2 := card_deleteVerts_add (aug G d) W
    rw [show W.ncard = 0 by omega, Nat.add_zero, Nat.card_sum, Nat.card_fin] at h2
    rw [odd_ncard_oddComponents, h2] at hodd
    exact Nat.not_even_iff_odd.2 hodd hpar

/-- **The Tutte–Berge formula** (existence half). A finite graph has a matching `M` and a vertex
set `U` with `|V| + |U| ≤ 2 |M| + odd(G − U)`. -/
theorem exists_tutte_berge [Finite V] (G : SimpleGraph V) :
    ∃ (M : G.Subgraph) (U : Set V), M.IsMatching ∧
      Nat.card V + U.ncard ≤ 2 * M.edgeSet.ncard + oddCount G U := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨U0, hU0⟩ := Finite.exists_max (fun U : Set V => (oddCount G U : ℤ) - U.ncard)
  have h0 := hU0 ∅
  rw [Set.ncard_empty] at h0
  set d := oddCount G U0 - U0.ncard with hd
  have hdU (U : Set V) : oddCount G U ≤ U.ncard + d := by
    have := hU0 U
    omega
  have hpar : Even (Nat.card V + d) := by
    have := card_deleteVerts_add G U0
    rw [show Nat.card V + d = Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts + oddCount G U0 by
      omega, Nat.even_add']
    exact (odd_ncard_oddComponents _).symm
  obtain ⟨M', hM'⟩ := tutte.2 (aug_no_tutteViolator G d hdU hpar)
  let M : G.Subgraph :=
    { verts := {a | ∃ b, M'.Adj (.inl a) (.inl b)}
      Adj a b := M'.Adj (.inl a) (.inl b)
      adj_sub := fun h => aug_adj_inl_inl.1 (M'.adj_sub h)
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hM : M.IsMatching := by
    rintro a ⟨b, hb⟩
    exact ⟨b, hb, fun c hc => Sum.inl_injective (hM'.1.eq_of_adj_left hc hb)⟩
  choose p hp using fun a : V => (hM'.1 (hM'.2 (.inl a))).exists
  have hcompl : (M.vertsᶜ).ncard ≤ (Set.range (Sum.inr : Fin d → V ⊕ Fin d)).ncard := by
    refine Set.ncard_le_ncard_of_injOn p (fun a ha => ?_) fun a _ a' _ h =>
      Sum.inl_injective (hM'.1.eq_of_adj_right (hp a) (h ▸ hp a'))
    rcases hpa : p a with b | i
    · exact absurd ⟨b, hpa ▸ hp a⟩ ha
    · exact ⟨i, rfl⟩
  rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hcompl
  have h2 : M.verts.ncard = 2 * M.edgeSet.ncard := by
    rw [Subgraph.isMatching_iff_forall_degree] at hM
    rw [← M.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective), ← coe_edgeFinset, Set.ncard_coe_finset,
      ← sum_degrees_eq_twice_card_edges, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_eq_sum_ones]
    exact Fintype.sum_congr _ _ fun v => by rw [Subgraph.coe_degree]; convert (hM _ v.2).symm
  have h3 := Set.ncard_add_ncard_compl M.verts
  exact ⟨M, U0, by assumption, by omega⟩

end BergeMatching

namespace OMA757Dual
open Finset SimpleGraph
open scoped Classical

private lemma incidence_count {A : Finset ℝ} {E V : Finset (Finset ℝ)}
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (deg : ∀ v ∈ A, (E.filter fun e => v ∈ e).card ≤ 2) (sub : V ⊆ E) :
    let X := V.biUnion id
    11*V.card + (if Odd V.card then 17 else 0) ≤ 10*X.card := by
  classical
  intro X
  have each {e} (he : e ∈ V) : e ⊆ X := subset_biUnion_of_mem id he
  have lo (e) (he : e ∈ V) : 3 ≤ (X.bipartiteAbove (fun e v => v ∈ e) e).card := by
    rw [bipartiteAbove, filter_mem_eq_inter, inter_eq_right.mpr (each he), (uniform e (sub he)).2]
  have hi (v) (hv : v ∈ X) : (V.bipartiteBelow (fun e v => v ∈ e) v).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ sub)).trans
      (deg v (biUnion_subset.mpr (fun e he => (uniform e (sub he)).1) hv))
  have count := card_nsmul_le_card_nsmul (R := ℕ) (fun (e : Finset ℝ) (v : ℝ) => v ∈ e) lo hi
  change V.card * 3 ≤ X.card * 2 at count
  split_ifs with odd
  · obtain ⟨k,hk⟩ := odd
    obtain ⟨e,he⟩ := card_pos.mp (show 0<V.card by omega)
    have large := card_le_card (each he)
    rw [(uniform e (sub he)).2] at large
    omega
  · omega

private lemma barrier_bound {A : Finset ℝ} {E : Finset (Finset ℝ)}
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (deg : ∀ v ∈ A, (E.filter fun e => v ∈ e).card ≤ 2)
    (G : SimpleGraph E) (graph : ∀ i j : E, G.Adj i j ↔ i ≠ j ∧ (i.val ∩ j.val).Nonempty)
    (S : Set E) : 11*E.card + 17*BergeMatching.oddCount G S ≤ 10*A.card + 17*S.ncard := by
  classical
  let R := (⊤ : G.Subgraph).deleteVerts S
  let C := R.coe.ConnectedComponent
  let : Fintype R.verts := Fintype.ofFinite _
  let : Fintype C := Fintype.ofFinite _
  let edge (i : R.verts) : Finset ℝ := i.val.val
  have ei : Function.Injective edge := fun _ _ h => Subtype.ext (Subtype.ext h)
  let V (c : C) := c.supp.toFinset.image edge
  let X (c : C) := (V c).biUnion id
  have vsub (c : C) : V c ⊆ E := image_subset_iff.mpr fun i _ => i.val.2
  have vc (c : C) : (V c).card = c.supp.ncard :=
    (card_image_of_injective _ ei).trans (Set.ncard_eq_toFinset_card' _).symm
  have total : (∑ c : C, (V c).card) = Nat.card R.verts := by
    simp_rw [vc]
    rw [← finsum_eq_sum_of_fintype, ← Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _)
      R.coe.pairwise_disjoint_supp_connectedComponent, R.coe.iUnion_connectedComponentSupp,
      Set.ncard_univ]
  have odd : (∑ c : C, if Odd (V c).card then 17 else 0) = 17*BergeMatching.oddCount G S := by
    simp_rw [vc]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    change _ = 17*R.coe.oddComponents.ncard
    rw [Set.ncard_eq_toFinset_card']
    congr 2
    ext
    simp [oddComponents]
  have disj : ((univ : Finset C) : Set C).PairwiseDisjoint X := by
    refine fun c _ d _ ne => disjoint_left.mpr fun x hc hd => ne ?_
    simp only [X, V, mem_biUnion, mem_image, Set.mem_toFinset, ConnectedComponent.mem_supp_iff,
      id] at hc hd
    obtain ⟨_, ⟨i, rfl, rfl⟩, hxi⟩ := hc
    obtain ⟨_, ⟨j, rfl, rfl⟩, hxj⟩ := hd
    by_cases eq : i = j
    · rw [eq]
    · exact ConnectedComponent.connectedComponentMk_eq_of_adj
        ⟨i.property,j.property,(graph _ _).mpr ⟨fun h => eq (Subtype.ext h),x,mem_inter.mpr ⟨hxi,hxj⟩⟩⟩
  have parts : (∑ c : C,(X c).card) ≤ A.card :=
    (card_biUnion disj).symm.trans_le (card_le_card (biUnion_subset.mpr fun c _ =>
      biUnion_subset.mpr fun e he => (uniform e (vsub c he)).1))
  have sum := sum_le_sum (s:=(univ : Finset C)) (fun c _ => incidence_count uniform deg (vsub c))
  change (∑ c : C, (11*(V c).card + (if Odd (V c).card then 17 else 0))) ≤ ∑ c : C,10*(X c).card at sum
  rw [sum_add_distrib,← mul_sum,← mul_sum,total,odd] at sum
  have card : Nat.card R.verts + S.ncard = Nat.card E := BergeMatching.card_deleteVerts_add G S
  rw [Nat.card_eq_finsetCard] at card
  omega

private lemma extract {A : Finset ℝ} {E : Finset (Finset ℝ)}
    (uniform : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (deg : ∀ v ∈ A, (E.filter fun e => v ∈ e).card ≤ 2)
    (G : SimpleGraph E) (graph : ∀ i j : E, G.Adj i j ↔ i ≠ j ∧ (i.val ∩ j.val).Nonempty)
    (M : G.Subgraph) (hm : M.IsMatching) :
    let L := fun v : ℝ => E.filter fun e => v ∈ e
    ∃ T ⊆ A, T.card = M.edgeSet.ncard ∧ (∀ v ∈ T, (L v).card = 2) ∧
      (T : Set ℝ).PairwiseDisjoint L := by
  classical
  intro L
  let : Fintype M.edgeSet := Fintype.ofFinite _
  have ends : ∀ z ∈ M.edgeSet, ∃ i j : E, z = s(i,j) ∧ M.Adj i j :=
    Sym2.ind fun i j h => ⟨i,j,rfl,h⟩
  choose i j form adj using fun z : M.edgeSet => ends _ z.2
  have cross (z : M.edgeSet) := (graph _ _).mp (M.adj_sub (adj z))
  choose w hw using fun z => (cross z).2
  have inside (z) : w z ∈ A := (uniform _ (i z).property).1 (mem_inter.mp (hw z)).1
  have ne (z) : (i z).val ≠ (j z).val := fun h => (cross z).1 (Subtype.ext h)
  have both (z) : L (w z) = {(i z).val,(j z).val} := by
    refine (eq_of_subset_of_card_le ?_ (by simpa [ne z] using deg _ (inside z))).symm
    simp [insert_subset_iff,L,mem_inter.mp (hw z)]
  have recover (z) (e) (he : e ∈ L (w z)) : ∃ t u : E, t.val = e ∧ M.Adj t u ∧ z.val = s(t,u) := by
    rw [both, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    exacts [⟨_,_,rfl,adj z,form z⟩, ⟨_,_,rfl,(adj z).symm,(form z).trans Sym2.eq_swap⟩]
  have same (z z') (e) (he : e ∈ L (w z)) (he' : e ∈ L (w z')) : z=z' := by
    obtain ⟨t,u,rfl,h,hz⟩ := recover z e he
    obtain ⟨t',u',ht,h',hz'⟩ := recover z' _ he'
    cases Subtype.ext ht
    cases hm.eq_of_adj_left h h'
    exact Subtype.ext (hz.trans hz'.symm)
  have inj : Function.Injective w := fun z z' h => by
    have he : (i z).val ∈ L (w z) := by simp [both]
    exact same z z' _ he (h ▸ he)
  refine ⟨univ.image w, image_subset_iff.mpr fun z _ => inside z, ?_,
    forall_mem_image.mpr fun z _ => by simp [both z,ne z], ?_⟩
  · rw [card_image_of_injective _ inj,card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  · rw [coe_image]
    rintro _ ⟨z,_,rfl⟩ _ ⟨z',_,rfl⟩ ne
    exact disjoint_left.mpr fun e h₁ h₂ => ne (congrArg w (same z z' e h₁ h₂))

end OMA757Dual

theorem OMA.solution : OMA.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1_H3_R1.H1 := by
  classical
  intro A E uniform _ L deg
  let G : SimpleGraph E := .fromRel fun i j => (i.val ∩ j.val).Nonempty
  have graph (i j : E) : G.Adj i j ↔ i ≠ j ∧ (i.val ∩ j.val).Nonempty := by
    simp [G,Finset.inter_comm]
  obtain ⟨M,S,hm,hsize⟩ := BergeMatching.exists_tutte_berge G
  have bound := OMA757Dual.barrier_bound uniform deg G graph S
  obtain ⟨T,sub,size,two,disj⟩ := OMA757Dual.extract uniform deg G graph M hm
  refine ⟨T,sub,two,disj,?_⟩
  rw [Nat.card_eq_finsetCard] at hsize
  omega
