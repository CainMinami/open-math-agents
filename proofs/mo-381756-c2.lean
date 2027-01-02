import OMAStatements.S_mo_381756_c2
import Mathlib

open Finset Polynomial OMA.S_mo_381756_c2
open scoped Classical

namespace OMA.P_mo_381756_c2

private lemma numComponents_empty {V : Type} [Fintype V] [DecidableEq V] :
    numComponents (∅ : Finset (Sym2 V)) = Fintype.card V := by
  unfold numComponents
  have heq : spanningSubgraph (∅ : Finset (Sym2 V)) = ⊥ := by
    ext u v; simp [spanningSubgraph]
  rw [heq]
  have e : (⊥ : SimpleGraph V).ConnectedComponent ≃ V := {
    toFun := Quot.lift id (fun u v h => by
      obtain ⟨w⟩ := h
      cases w with
      | nil => rfl
      | cons hadj _ => exact hadj.elim)
    invFun := (⊥ : SimpleGraph V).connectedComponentMk
    left_inv := fun x => by
      induction x using SimpleGraph.ConnectedComponent.ind with
      | _ v => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

private lemma not_reachable_of_acyclic {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    {A : Finset (Sym2 V)} (hAG : A ⊆ G.edgeFinset)
    {u v : V} (hadj : G.Adj u v) (hnot : s(u, v) ∉ A) :
    ¬ (spanningSubgraph A).Reachable u v := by
  intro hreach
  obtain ⟨w⟩ := hreach
  have hle : spanningSubgraph A ≤ G := by
    intro a b hab
    exact SimpleGraph.mem_edgeFinset.mp (hAG hab.1)
  let p := w.toPath
  let pG : G.Walk u v := p.1.map (SimpleGraph.Hom.ofLE hle)
  have hpG_not : s(u, v) ∉ pG.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_map] at hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    have he' : e = s(u, v) := by
      induction e using Sym2.ind with
      | _ a b => exact heq
    subst he'
    have hmemA : s(u, v) ∈ A := (p.1.edges_subset_edgeSet he).1
    exact hnot hmemA
  have hpG_path : pG.IsPath := p.2.map (f := SimpleGraph.Hom.ofLE hle) Function.injective_id
  have h1_path : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
  have heq : pG = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
    congrArg Subtype.val (hG.path_unique ⟨pG, hpG_path⟩ ⟨_, h1_path⟩)
  exact hpG_not (by rw [heq]; simp)

private lemma numComponents_insert {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    {A : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ A) (hsub : insert e A ⊆ G.edgeFinset) :
    numComponents (insert e A) + 1 = numComponents A := by
  induction e using Sym2.ind with
  | _ u v =>
    have heG : s(u, v) ∈ G.edgeFinset := hsub (Finset.mem_insert_self _ _)
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
    have hAG : A ⊆ G.edgeFinset := (Finset.subset_insert _ _).trans hsub
    have hnr : ¬ (spanningSubgraph A).Reachable u v := not_reachable_of_acyclic hG hAG hadj he
    let H := spanningSubgraph A
    let H' := spanningSubgraph (insert s(u, v) A)
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype H'.ConnectedComponent := Fintype.ofFinite _
    have hle : H ≤ H' := by
      intro a b hab
      exact ⟨Finset.mem_insert_of_mem hab.1, hab.2⟩
    let φ : H.ConnectedComponent → H'.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
    have hsurj : Function.Surjective φ := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x => exact ⟨H.connectedComponentMk x, rfl⟩
    have hne_uv : H.connectedComponentMk u ≠ H.connectedComponentMk v := by
      intro heq; exact hnr (SimpleGraph.ConnectedComponent.eq.mp heq)
    have hφ_uv : φ (H.connectedComponentMk u) = φ (H.connectedComponentMk v) := by
      apply SimpleGraph.ConnectedComponent.eq.mpr
      exact SimpleGraph.Adj.reachable ⟨Finset.mem_insert_self _ _, hadj.ne⟩
    have hreach_iff : ∀ a b : V, H'.Reachable a b ↔
        H.Reachable a b ∨ (H.Reachable a u ∧ H.Reachable v b) ∨ (H.Reachable a v ∧ H.Reachable u b) := by
      intro a b
      constructor
      · intro hr
        obtain ⟨w⟩ := hr
        induction w with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons x y z hxy _ ih =>
          have hstep : H.Reachable x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
            rcases Finset.mem_insert.mp hxy.1 with heq | hmemA
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inl (SimpleGraph.Adj.reachable ⟨hmemA, hxy.2⟩)
          rcases hstep with hxyH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (hxyH.trans h)
            · exact Or.inr (Or.inl ⟨hxyH.trans h1, h2⟩)
            · exact Or.inr (Or.inr ⟨hxyH.trans h1, h2⟩)
          · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact Or.inl (h1.symm.trans h2)
            · exact Or.inl h2
          · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact Or.inl h2
            · exact Or.inl (h1.symm.trans h2)
      · have huv' : H'.Adj u v := ⟨Finset.mem_insert_self _ _, hadj.ne⟩
        rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h.map (SimpleGraph.Hom.ofLE hle)
        · exact (h1.map (SimpleGraph.Hom.ofLE hle)).trans
            (huv'.reachable.trans (h2.map (SimpleGraph.Hom.ofLE hle)))
        · exact (h1.map (SimpleGraph.Hom.ofLE hle)).trans
            (huv'.symm.reachable.trans (h2.map (SimpleGraph.Hom.ofLE hle)))
    -- φ restricts to a bijection on {c : H.ConnectedComponent // c ≠ H.connectedComponentMk v}
    let S := (Finset.univ : Finset H.ConnectedComponent).erase (H.connectedComponentMk v)
    have hcard_eq : S.card = Fintype.card H'.ConnectedComponent := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun c _ => φ c) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro c1 hc1 c2 hc2 heq
        have hc1v : c1 ≠ H.connectedComponentMk v := (Finset.mem_erase.mp hc1).1
        have hc2v : c2 ≠ H.connectedComponentMk v := (Finset.mem_erase.mp hc2).1
        induction c1 using SimpleGraph.ConnectedComponent.ind with
        | _ a =>
          induction c2 using SimpleGraph.ConnectedComponent.ind with
          | _ b =>
            have hr : H'.Reachable a b := SimpleGraph.ConnectedComponent.eq.mp heq
            rcases (hreach_iff a b).mp hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact SimpleGraph.ConnectedComponent.eq.mpr h
            · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h2.symm) hc2v
            · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h1) hc1v
      · intro c' _
        obtain ⟨c, rfl⟩ := hsurj c'
        by_cases hcv : c = H.connectedComponentMk v
        · subst hcv
          refine ⟨H.connectedComponentMk u, Finset.mem_erase.mpr ⟨hne_uv, Finset.mem_univ _⟩, hφ_uv⟩
        · exact ⟨c, Finset.mem_erase.mpr ⟨hcv, Finset.mem_univ _⟩, rfl⟩
    unfold numComponents
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hcard_eq]
    have := Finset.card_erase_add_one (Finset.mem_univ (H.connectedComponentMk v))
    simpa [S] using this

private lemma numComponents_add_card {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (A : Finset (Sym2 V)) (hAG : A ⊆ G.edgeFinset) :
    numComponents A + A.card = Fintype.card V := by
  induction A using Finset.induction_on with
  | empty => simpa using numComponents_empty
  | @insert e s he ih =>
    have hsG : s ⊆ G.edgeFinset := (Finset.subset_insert _ _).trans hAG
    have h1 := numComponents_insert hG he hAG
    have h2 := ih hsG
    rw [Finset.card_insert_of_notMem he]
    omega

private lemma chromaticPoly_forest {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    chromaticPoly G = X ^ Nat.card G.ConnectedComponent * (X - 1) ^ G.edgeFinset.card := by
  have hfull : spanningSubgraph G.edgeFinset = G := by
    ext u v
    simp only [spanningSubgraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
      SimpleGraph.mem_edgeFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
  have hc : numComponents G.edgeFinset = Nat.card G.ConnectedComponent := by
    unfold numComponents; rw [hfull]
  have hV : Nat.card G.ConnectedComponent + G.edgeFinset.card = Fintype.card V := by
    rw [← hc]; exact numComponents_add_card hG G.edgeFinset Subset.rfl
  unfold chromaticPoly
  have hterm : ∀ A ∈ G.edgeFinset.powerset,
      (-1 : ℤ[X]) ^ A.card * X ^ numComponents A =
      X ^ Nat.card G.ConnectedComponent * ((-1 : ℤ[X]) ^ A.card * X ^ (G.edgeFinset.card - A.card)) := by
    intro A hA
    have hAG : A ⊆ G.edgeFinset := Finset.mem_powerset.mp hA
    have hAcard : A.card ≤ G.edgeFinset.card := Finset.card_le_card hAG
    have hnc := numComponents_add_card hG A hAG
    have hexp : numComponents A = Nat.card G.ConnectedComponent + (G.edgeFinset.card - A.card) := by omega
    rw [hexp, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hprod := Finset.prod_add (fun _ : Sym2 V => (-1 : ℤ[X])) (fun _ : Sym2 V => X) G.edgeFinset
  simp only [Finset.prod_const] at hprod
  have hsub : (-1 : ℤ[X]) + X = X - 1 := by ring
  rw [hsub] at hprod
  rw [hprod]
  apply Finset.sum_congr rfl
  intro A hA
  have hAG : A ⊆ G.edgeFinset := Finset.mem_powerset.mp hA
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAG]

end OMA.P_mo_381756_c2

theorem OMA.solution : type_of% @OMA.S_mo_381756_c2.main := by
  intro V _ _ G _ hG
  dsimp only
  have hpoly := OMA.P_mo_381756_c2.chromaticPoly_forest G hG
  refine ⟨hpoly, ?_⟩
  intro p k b hp hk hb
  have _ : Fact p.Prime := ⟨hp⟩
  rw [hpoly]
  have he : ((X ^ Nat.card G.ConnectedComponent * (X - 1) ^ G.edgeFinset.card : ℤ[X]).coeff
      (Nat.card G.ConnectedComponent + (G.edgeFinset.card - k))).natAbs =
      G.edgeFinset.card.choose k := by
    rw [add_comm (Nat.card G.ConnectedComponent), coeff_X_pow_mul, sub_eq_add_neg, add_pow]
    simp only [finsetSum_coeff, coeff_mul_natCast, show (-1 : ℤ[X]) = C (-1) by simp,
      ← C_pow, mul_comm (X ^ _), coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single (G.edgeFinset.card - k)]
    · simp [hk, Nat.choose_symm hk, Int.natAbs_mul, Int.natAbs_pow]
    · intro i _ hi; simp [hi.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [he]
  exact padicValNat_choose hk hb
