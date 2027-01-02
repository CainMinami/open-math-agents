import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R4
import Mathlib.Tactic

-- Proof of ReconstructionConjecture.edge_reconstruction_conjecture.R4.H2:
-- Lovasz (1972) dense-half edge-reconstructibility theorem via inclusion-exclusion on
-- spanning subgraph embeddings.

section

open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

-- number of permutations sending the edges in S into K
private noncomputable def spanCount {n : ℕ} (S : Finset (Sym2 (Fin n))) (K : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ e ∈ S, e.map π ∈ K.edgeSet).card

-- Kelly's lemma: counts of proper subgraphs are determined by the edge deck
private lemma kelly {n : ℕ} (G H : SimpleGraph (Fin n)) (hhyp : EdgeHypomorphic G H)
    (hcard : G.edgeFinset.card = H.edgeFinset.card) (S : Finset (Sym2 (Fin n)))
    (hlt : S.card < G.edgeFinset.card) : spanCount S G = spanCount S H := by
  obtain ⟨σ, hσ⟩ := hhyp
  have hcount : ∀ K : SimpleGraph (Fin n),
      ∑ e : K.edgeSet, spanCount S (K.deleteEdges {e.1}) =
      (K.edgeFinset.card - S.card) * spanCount S K := by
    intro K
    rw [mul_comm, spanCount, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    simp only [spanCount, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, forall₂_and, ite_and]
    split_ifs with h
    · have hsub : S.image (Sym2.map π) ⊆ K.edgeFinset := by simpa [Finset.image_subset_iff] using h
      rw [← Finset.card_image_of_injective S (Sym2.map.injective π.injective),
        ← Finset.card_sdiff_of_subset hsub, Finset.sdiff_eq_filter, Finset.card_filter,
        edgeFinset, ← Finset.sum_set_coe]
      exact Finset.sum_congr rfl fun x _ => if_congr (by simp) rfl rfl
    · simp
  have h := hcount G
  rw [Fintype.sum_equiv σ _ (fun e : H.edgeSet => spanCount S (H.deleteEdges {e.1})) fun e => ?_,
    hcount H, ← hcard] at h
  · exact (Nat.eq_of_mul_eq_mul_left (by omega) h).symm
  obtain ⟨f⟩ := hσ e
  refine Finset.card_equiv (Equiv.mulLeft f.toEquiv) fun π => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall₂_congr fun x _ => ?_
  rw [← f.map_mem_edgeSet_iff, Sym2.map_map]
  rfl

-- inclusion-exclusion over the edges of the complement
private lemma incl_excl {n : ℕ} (X G : SimpleGraph (Fin n)) :
    (spanCount X.edgeFinset G : ℤ) =
      ∑ S ∈ Gᶜ.edgeFinset.powerset, (-1 : ℤ) ^ S.card * spanCount S X := by
  have h : ∀ σ : Equiv.Perm (Fin n), ∑ S ∈ Gᶜ.edgeFinset.powerset,
      (if ∀ e ∈ S, e.map σ ∈ X.edgeSet then (-1 : ℤ) ^ S.card else 0) =
      if ∀ e ∈ X.edgeFinset, e.map σ.symm ∈ G.edgeSet then 1 else 0 := by
    intro σ
    have e : (Gᶜ.edgeFinset.powerset.filter fun S => ∀ e ∈ S, e.map σ ∈ X.edgeSet) =
        (Gᶜ.edgeFinset.filter fun e => e.map σ ∈ X.edgeSet).powerset := by
      ext
      simp [Finset.subset_iff, forall_and]
    rw [← Finset.sum_filter, e, Finset.sum_powerset_neg_one_pow_card]
    refine if_congr ?_ rfl rfl
    simp only [Finset.filter_eq_empty_iff, mem_edgeFinset]
    constructor
    · intro h e he
      induction e with | _ a b => ?_
      by_contra hn
      exact h (x := s(σ.symm a, σ.symm b)) ⟨σ.symm.injective.ne (X.ne_of_adj he), hn⟩ (by simpa using he)
    · intro h e
      induction e with | _ a b => exact fun hc hX => hc.2 (by simpa using h _ hX)
  simp only [spanCount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  push_cast
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, h]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl

theorem OMA.solution : OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R4.H2 := by
  intro n G H hm hdense hhyp
  have hcard : G.edgeFinset.card = H.edgeFinset.card := by
    obtain ⟨σ, _⟩ := hhyp
    simpa only [edgeFinset_card] using Fintype.card_congr σ
  have hcompl : Gᶜ.edgeFinset.card < G.edgeFinset.card := by
    have : Gᶜ.edgeFinset.card + G.edgeFinset.card = n.choose 2 := by
      rw [← Finset.card_union_of_disjoint (disjoint_edgeFinset.2 disjoint_compl_left), ← edgeFinset_sup]
      convert card_edgeFinset_top_eq_card_choose_two (V := Fin n)
      · exact compl_sup_eq_top
      · simp
    omega
  have heq : (spanCount H.edgeFinset G : ℤ) = spanCount G.edgeFinset G := by
    rw [incl_excl, incl_excl]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [kelly G H hhyp hcard S ((Finset.card_le_card (Finset.mem_powerset.1 hS)).trans_lt hcompl)]
  have hpos : 0 < spanCount G.edgeFinset G := Finset.card_pos.2 ⟨1, by simp⟩
  obtain ⟨π, hπ⟩ := Finset.card_pos.1 (show 0 < spanCount H.edgeFinset G by omega)
  have h := Finset.eq_of_subset_of_card_le (s := H.edgeFinset.image (Sym2.map π)) (t := G.edgeFinset)
    (by simpa [Finset.image_subset_iff] using hπ)
    (by rw [Finset.card_image_of_injective _ (Sym2.map.injective π.injective), hcard])
  refine ⟨(⟨π, fun {a b} => ?_⟩ : H ≃g G).symm⟩
  change s(π a, π b) ∈ G.edgeSet ↔ s(a, b) ∈ H.edgeSet
  rw [← mem_edgeFinset, ← mem_edgeFinset, ← h]
  exact (Sym2.map.injective π.injective).mem_finset_image (a := s(a, b))

end
