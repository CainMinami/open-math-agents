import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R4
import Mathlib.Tactic

-- Proof of ReconstructionConjecture.edge_reconstruction_conjecture.R4.H2:
-- Lovasz (1972) dense-half edge-reconstructibility theorem via inclusion-exclusion on
-- spanning subgraph embeddings.

open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

private def IsSpanEmb {n : ℕ} (F K : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ u v : Fin n, F.Adj u v → K.Adj (π u) (π v)

private noncomputable def spanCount {n : ℕ} (F K : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π => IsSpanEmb F K π).card

private lemma isSpanEmb_iff_edgeFinset {n : ℕ} (F K : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    IsSpanEmb F K π ↔ ∀ e ∈ F.edgeFinset, Sym2.map π e ∈ K.edgeFinset := by
  constructor
  · intro h e he
    rw [mem_edgeFinset] at he ⊢
    induction e using Sym2.inductionOn with
    | _ a b => exact h a b (F.mem_edgeSet.mp he)
  · intro h u v huv
    have hm := h s(u, v) (mem_edgeFinset.mpr huv)
    exact K.mem_edgeSet.mp (mem_edgeFinset.mp hm)

private lemma spanCount_congr_right {n : ℕ} (F K₁ K₂ : SimpleGraph (Fin n)) (f : K₁ ≃g K₂) :
    spanCount F K₁ = spanCount F K₂ := by
  unfold spanCount
  refine Finset.card_bij (fun π _ => π.trans f.toEquiv) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro u v huv
    exact f.map_rel_iff.mpr (hπ u v huv)
  · intro π₁ _ π₂ _ h
    exact Equiv.ext fun x => f.injective (Equiv.congr_fun h x)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    refine ⟨π.trans f.symm.toEquiv, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v huv
      exact f.symm.map_rel_iff.mpr (hπ u v huv)
    · ext x; simp

private lemma spanCount_compl_swap {n : ℕ} (A B : SimpleGraph (Fin n)) :
    spanCount A B = spanCount Bᶜ Aᶜ := by
  unfold spanCount
  refine Finset.card_bij (fun π _ => π.symm) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro u v huv
    rw [compl_adj] at huv ⊢
    refine ⟨fun h => huv.1 (π.symm.injective h), fun hadj => huv.2 ?_⟩
    have h1 := hπ (π.symm u) (π.symm v) hadj
    simpa using h1
  · intro π₁ _ π₂ _ h
    exact Equiv.symm_bijective.injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨σ.symm, ?_, σ.symm_symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro u v huv
    by_contra hnot
    have hne : σ.symm u ≠ σ.symm v := fun h => A.ne_of_adj huv (σ.symm.injective h)
    have hc := hσ (σ.symm u) (σ.symm v) (by rw [compl_adj]; exact ⟨hne, hnot⟩)
    rw [compl_adj] at hc
    exact hc.2 (by simpa using huv)

private lemma iso_of_spanCount_pos_of_card_eq {n : ℕ} (G H : SimpleGraph (Fin n))
    (hcard : G.edgeFinset.card = H.edgeFinset.card) (hpos : 0 < spanCount G H) :
    Nonempty (G ≃g H) := by
  obtain ⟨π, hπ⟩ := Finset.card_pos.mp hpos
  have hemb : IsSpanEmb G H π := (Finset.mem_filter.mp hπ).2
  have himg_sub : G.edgeFinset.image (Sym2.map π) ⊆ H.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    exact (isSpanEmb_iff_edgeFinset G H π).mp hemb e' he'
  have himg_card : (G.edgeFinset.image (Sym2.map π)).card = G.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective π.injective)
  have himg_eq : G.edgeFinset.image (Sym2.map π) = H.edgeFinset :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  refine ⟨⟨π, ?_⟩⟩
  intro a b
  constructor
  · intro hadj
    have hmem : s(π a, π b) ∈ G.edgeFinset.image (Sym2.map π) := by
      rw [himg_eq]; exact mem_edgeFinset.mpr hadj
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hmem
    have hpe : Sym2.map π e' = Sym2.map π s(a, b) := heq
    have he'eq : e' = s(a, b) := Sym2.map.injective π.injective hpe
    rw [he'eq] at he'
    exact G.mem_edgeSet.mp (mem_edgeFinset.mp he')
  · exact hemb a b

private lemma kelly_spanCount_eq {n : ℕ} (G H : SimpleGraph (Fin n))
    (hhyp : EdgeHypomorphic G H) (F : SimpleGraph (Fin n))
    (hlt : F.edgeFinset.card < G.edgeFinset.card) :
    spanCount F G = spanCount F H := by
  obtain ⟨σ, hσ⟩ := hhyp
  have hcard_eq : G.edgeFinset.card = H.edgeFinset.card := by
    have h1 : Fintype.card G.edgeSet = G.edgeFinset.card := by rw [← Set.toFinset_card]; rfl
    have h2 : Fintype.card H.edgeSet = H.edgeFinset.card := by rw [← Set.toFinset_card]; rfl
    rw [← h1, ← h2]
    exact Fintype.card_congr σ
  have hcount : ∀ K : SimpleGraph (Fin n),
      (∑ e : K.edgeSet, spanCount F (K.deleteEdges {(e : Sym2 (Fin n))})) =
      (K.edgeFinset.card - F.edgeFinset.card) * spanCount F K := by
    intro K
    unfold spanCount
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ π : Equiv.Perm (Fin n),
        (∑ e : K.edgeSet, if IsSpanEmb F (K.deleteEdges {(e : Sym2 (Fin n))}) π then 1 else 0) =
        if IsSpanEmb F K π then K.edgeFinset.card - F.edgeFinset.card else 0 := by
      intro π
      by_cases hemb : IsSpanEmb F K π
      · rw [if_pos hemb]
        have hfilt : ((Finset.univ : Finset K.edgeSet).filter fun e : K.edgeSet =>
            IsSpanEmb F (K.deleteEdges {e.1}) π) =
            (Finset.univ : Finset K.edgeSet).filter fun e : K.edgeSet =>
              e.1 ∉ F.edgeFinset.image (Sym2.map π) := by
          refine Finset.ext fun e => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hdel hmem
            obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hmem
            have he'set : e' ∈ F.edgeSet := mem_edgeFinset.mp he'
            have hKdel : Sym2.map π e' ∈ (K.deleteEdges {e.1}).edgeSet := by
              induction e' using Sym2.inductionOn with
              | _ a b => exact hdel a b (F.mem_edgeSet.mp he'set)
            rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hKdel
            exact hKdel.2 heq
          · intro hnot u v huv
            rw [deleteEdges_adj, Set.mem_singleton_iff]
            refine ⟨hemb u v huv, fun heq => hnot ?_⟩
            exact Finset.mem_image.mpr ⟨s(u, v), mem_edgeFinset.mpr huv, heq⟩
        rw [Finset.sum_boole, Nat.cast_id, hfilt]
        have hbij : ((Finset.univ : Finset K.edgeSet).filter fun e : K.edgeSet =>
            e.1 ∉ F.edgeFinset.image (Sym2.map π)).card =
            (K.edgeFinset \ F.edgeFinset.image (Sym2.map π)).card := by
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_filter] at he
            exact Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr e.2, he.2⟩
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he
            rw [Finset.mem_sdiff] at he
            exact ⟨⟨e, mem_edgeFinset.mp he.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
        rw [hbij]
        have hsub : F.edgeFinset.image (Sym2.map π) ⊆ K.edgeFinset := by
          intro e he
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
          exact (isSpanEmb_iff_edgeFinset F K π).mp hemb e' he'
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          Finset.card_image_of_injective _ (Sym2.map.injective π.injective)]
      · rw [if_neg hemb]
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [if_neg]
        intro hdel
        exact hemb (fun u v huv => (hdel u v huv).1)
    rw [Finset.sum_congr rfl fun π _ => hinner π]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
    congr 1
    exact Finset.card_filter _ _
  have hsum_eq :
      (∑ e : G.edgeSet, spanCount F (G.deleteEdges {(e : Sym2 (Fin n))})) =
      (∑ e : H.edgeSet, spanCount F (H.deleteEdges {(e : Sym2 (Fin n))})) := by
    refine Fintype.sum_equiv σ _ _ fun e => ?_
    obtain ⟨f⟩ := hσ e
    exact spanCount_congr_right F _ _ f
  rw [hcount G, hcount H, ← hcard_eq] at hsum_eq
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum_eq

private lemma spanCount_incl_excl {n : ℕ} (F K : SimpleGraph (Fin n)) :
    (spanCount F K : ℤ) =
      ∑ S ∈ F.edgeFinset.powerset,
        ((-1 : ℤ) ^ S.card) * (spanCount (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) Kᶜ : ℤ) := by
  have hS_emb : ∀ (S : Finset (Sym2 (Fin n))), S ⊆ F.edgeFinset →
      ∀ (π : Equiv.Perm (Fin n)),
        IsSpanEmb (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) Kᶜ π ↔
          S ⊆ F.edgeFinset.filter (fun e => Sym2.map π e ∉ K.edgeFinset) := by
    intro S hSF π
    constructor
    · intro hS e heS
      have heF : e ∈ F.edgeFinset := hSF heS
      refine Finset.mem_filter.mpr ⟨heF, ?_⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hne : a ≠ b := F.ne_of_adj (F.mem_edgeSet.mp (mem_edgeFinset.mp heF))
        have hadjS : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Adj a b := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨heS, hne⟩
        have hc := hS a b hadjS
        rw [compl_adj] at hc
        intro hmem
        exact hc.2 (K.mem_edgeSet.mp (mem_edgeFinset.mp hmem))
    · intro hsub u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      have hm := Finset.mem_filter.mp (hsub huv.1)
      rw [compl_adj]
      refine ⟨fun h => huv.2 (π.injective h), fun hadj => hm.2 ?_⟩
      exact mem_edgeFinset.mpr hadj
  have h_alt : ∀ (B : Finset (Sym2 (Fin n))),
      (∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card) = if B = ∅ then 1 else 0 := by
    intro B
    by_cases hB : B = ∅
    · subst hB; simp
    · rw [if_neg hB]
      have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
      have hprod := Finset.prod_add (s := B) (f := fun _ => (-1 : ℤ)) (g := fun _ => (1 : ℤ))
      have hzero : ∏ _x ∈ B, ((-1 : ℤ) + (1 : ℤ)) = 0 := by
        obtain ⟨x, hx⟩ := hne
        exact Finset.prod_eq_zero hx (by ring)
      rw [hzero] at hprod
      symm
      calc (0 : ℤ) = ∑ S ∈ B.powerset, (∏ _x ∈ S, (-1 : ℤ)) * (∏ _x ∈ B \ S, (1 : ℤ)) := hprod
        _ = ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card := by
            refine Finset.sum_congr rfl fun S _ => ?_
            simp
  have hrhs :
      (∑ S ∈ F.edgeFinset.powerset,
        ((-1 : ℤ) ^ S.card) *
          (spanCount (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) Kᶜ : ℤ)) =
      ∑ π : Equiv.Perm (Fin n),
        ∑ S ∈ (F.edgeFinset.filter fun e => Sym2.map π e ∉ K.edgeFinset).powerset,
          (-1 : ℤ) ^ S.card := by
    have h1 : ∀ S ∈ F.edgeFinset.powerset,
        ((-1 : ℤ) ^ S.card) *
          (spanCount (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) Kᶜ : ℤ) =
        ∑ π : Equiv.Perm (Fin n),
          if S ⊆ F.edgeFinset.filter (fun e => Sym2.map π e ∉ K.edgeFinset)
          then (-1 : ℤ) ^ S.card else 0 := by
      intro S hS
      have hSF : S ⊆ F.edgeFinset := Finset.mem_powerset.mp hS
      unfold spanCount
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
      congr 1
      congr 1
      congr 1
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hS_emb S hSF π
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h.trans (Finset.filter_subset _ _), h⟩
  rw [hrhs]
  have h2 : ∀ π : Equiv.Perm (Fin n),
      (∑ S ∈ (F.edgeFinset.filter fun e => Sym2.map π e ∉ K.edgeFinset).powerset,
        (-1 : ℤ) ^ S.card) =
      if IsSpanEmb F K π then (1 : ℤ) else 0 := by
    intro π
    rw [h_alt]
    by_cases hemb : IsSpanEmb F K π
    · have hempty : F.edgeFinset.filter (fun e => Sym2.map π e ∉ K.edgeFinset) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hnot
        exact hnot ((isSpanEmb_iff_edgeFinset F K π).mp hemb e he)
      rw [if_pos hempty, if_pos hemb]
    · have hne : F.edgeFinset.filter (fun e => Sym2.map π e ∉ K.edgeFinset) ≠ ∅ := by
        intro hemp
        apply hemb
        rw [isSpanEmb_iff_edgeFinset]
        intro e he
        by_contra hnot
        have hm : e ∈ F.edgeFinset.filter (fun e => Sym2.map π e ∉ K.edgeFinset) :=
          Finset.mem_filter.mpr ⟨he, hnot⟩
        rw [hemp] at hm
        exact Finset.notMem_empty e hm
      rw [if_neg hne, if_neg hemb]
  rw [Finset.sum_congr rfl fun π _ => h2 π]
  unfold spanCount
  rw [Finset.sum_boole]

private lemma card_compl_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    Gᶜ.edgeFinset.card + G.edgeFinset.card = n.choose 2 := by
  have hdisj : Disjoint Gᶜ.edgeFinset G.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_edgeFinset] at h1 h2
    induction e using Sym2.inductionOn with
    | _ a b =>
      have h1' : Gᶜ.Adj a b := Gᶜ.mem_edgeSet.mp h1
      rw [compl_adj] at h1'
      exact h1'.2 (G.mem_edgeSet.mp h2)
  have hunion : Gᶜ.edgeFinset ∪ G.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    simp only [Finset.mem_union, mem_edgeFinset]
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, compl_adj, top_adj]
      constructor
      · rintro (⟨hne, _⟩ | hadj)
        · exact hne
        · exact G.ne_of_adj hadj
      · intro hne
        by_cases hadj : G.Adj a b
        · exact Or.inr hadj
        · exact Or.inl ⟨hne, hadj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

theorem OMA.solution : OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R4.H2 := by
  intro n G H hm hdense hhyp
  have hcard_eq : G.edgeFinset.card = H.edgeFinset.card := by
    obtain ⟨σ, _⟩ := hhyp
    have h1 : Fintype.card G.edgeSet = G.edgeFinset.card := by rw [← Set.toFinset_card]; rfl
    have h2 : Fintype.card H.edgeSet = H.edgeFinset.card := by rw [← Set.toFinset_card]; rfl
    rw [← h1, ← h2]
    exact Fintype.card_congr σ
  have hcompl_lt : Gᶜ.edgeFinset.card < G.edgeFinset.card := by
    have := card_compl_edgeFinset G
    omega
  have hGG : (spanCount G G : ℤ) =
      ∑ S ∈ Gᶜ.edgeFinset.powerset,
        ((-1 : ℤ) ^ S.card) *
          (spanCount (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) G : ℤ) := by
    rw [spanCount_compl_swap G G, spanCount_incl_excl Gᶜ Gᶜ, compl_compl]
    exact Finset.sum_congr (by ext S; simp [Finset.mem_powerset, Finset.subset_iff, mem_edgeFinset]) fun _ _ => rfl
  have hHG : (spanCount H G : ℤ) =
      ∑ S ∈ Gᶜ.edgeFinset.powerset,
        ((-1 : ℤ) ^ S.card) *
          (spanCount (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) H : ℤ) := by
    rw [spanCount_compl_swap H G, spanCount_incl_excl Gᶜ Hᶜ, compl_compl]
    exact Finset.sum_congr (by ext S; simp [Finset.mem_powerset, Finset.subset_iff, mem_edgeFinset]) fun _ _ => rfl
  have hterm_eq : ∀ S ∈ Gᶜ.edgeFinset.powerset,
      ((-1 : ℤ) ^ S.card) *
        (spanCount (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) G : ℤ) =
      ((-1 : ℤ) ^ S.card) *
        (spanCount (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) H : ℤ) := by
    intro S hS
    have hSF : S ⊆ Gᶜ.edgeFinset := Finset.mem_powerset.mp hS
    have hS_lt : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).edgeFinset.card < G.edgeFinset.card := by
      have hsub : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).edgeFinset ⊆ S := by
        intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.inductionOn with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he
          exact he.1
      exact ((Finset.card_le_card hsub).trans (Finset.card_le_card hSF)).trans_lt hcompl_lt
    rw [kelly_spanCount_eq G H hhyp _ (by convert hS_lt)]
  have heq_int : (spanCount H G : ℤ) = (spanCount G G : ℤ) := by
    rw [hHG, hGG]
    exact (Finset.sum_congr rfl hterm_eq).symm
  have heq : spanCount H G = spanCount G G := Int.ofNat.inj heq_int
  have hGG_pos : 0 < spanCount G G := by
    unfold spanCount
    exact Finset.card_pos.mpr ⟨Equiv.refl (Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => h⟩⟩
  have hHG_pos : 0 < spanCount H G := by omega
  obtain ⟨f⟩ := iso_of_spanCount_pos_of_card_eq H G hcard_eq.symm hHG_pos
  exact ⟨f.symm⟩
