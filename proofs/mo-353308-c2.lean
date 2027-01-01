import OMAStatements.S_mo_353308_c2

namespace OMA.S_mo_353308_c2
open SimpleGraph
variable {n : ℕ}

private theorem transport {G H : SimpleGraph (Fin n)} (f : G ≃g H) (x y : Fin n) :
    cls (G ⊔ edge x y) = cls (H ⊔ edge (f x) (f y)) := by
  apply Quotient.sound
  refine ⟨{ toEquiv := f.toEquiv, map_rel_iff' := ?_ }⟩
  intro a b
  change (H ⊔ edge (f x) (f y)).Adj (f a) (f b) ↔ (G ⊔ edge x y).Adj a b
  simp only [sup_adj, edge_adj, f.map_adj_iff, ne_eq, f.injective.eq_iff]

open Classical in
private theorem invariants (G : SimpleGraph (Fin n)) :
    (cls G).out.edgeFinset.card = G.edgeFinset.card ∧
    (cls G).out.maxDegree = G.maxDegree := by
  obtain ⟨f⟩ : Nonempty ((cls G).out ≃g G) := Quotient.exact (Quotient.out_eq (cls G))
  exact ⟨f.card_edgeFinset_eq, f.maxDegree_eq⟩

open Classical in
private theorem mem_layer (D k : ℕ) (q : Unlabelled n) :
    q ∈ layer n D k ↔ q.out.edgeFinset.card = k ∧ q.out.maxDegree ≤ D := by
  induction k generalizing q with
  | zero =>
    rw [layer, Finset.mem_singleton]
    constructor
    · rintro rfl
      have base (G : SimpleGraph (Fin n)) (hg : G = ⊥) :
          G.edgeFinset.card = 0 ∧ G.maxDegree ≤ D :=
        ⟨Finset.card_eq_zero.mpr (edgeFinset_eq_empty.mpr hg),
          le_trans (le_of_eq (maxDegree_eq_zero_iff.mpr hg)) (Nat.zero_le _)⟩
      rw [(invariants ⊥).1, (invariants ⊥).2]
      exact base ⊥ rfl
    · rintro ⟨h, _⟩
      have he : q.out = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp h)
      rw [← he]
      exact (Quotient.out_eq q).symm
  | succ k ih =>
    rw [layer, Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.mp (show q.out ≠ ⊥ from by
      intro he
      have hz := Finset.card_eq_zero.mpr (edgeFinset_eq_empty.mpr he)
      exact Nat.succ_ne_zero k (h.1.symm.trans hz))
    let H := q.out \ edge x y
    have restore : H ⊔ edge x y = q.out := sdiff_sup_cancel ((edge_le_iff q.out).mpr (.inr hxy))
    have absent : ¬ H.Adj x y := by simp [H, sdiff_adj, edge_adj, hxy.ne]
    have sub : H ≤ q.out := sdiff_le
    clear_value H
    have hc : H.edgeFinset.card = k := by
      have hs := H.card_edgeFinset_sup_edge absent hxy.ne
      have same : (H ⊔ edge x y).edgeFinset.card = q.out.edgeFinset.card :=
        (show (H ⊔ edge x y) ≃g q.out from by rw [restore]).card_edgeFinset_eq
      exact Nat.succ.inj (hs.symm.trans (same.trans h.1))
    have hd : H.maxDegree ≤ D := (maxDegree_mono sub).trans h.2
    refine Finset.mem_biUnion.mpr ⟨cls H, (ih _).mpr ?_, ?_⟩
    · rw [(invariants H).1, (invariants H).2]
      exact ⟨hc, hd⟩
    · obtain ⟨f⟩ : Nonempty ((cls H).out ≃g H) := Quotient.exact (Quotient.out_eq (cls H))
      refine Finset.mem_image.mpr ⟨(f.symm x, f.symm y), Finset.mem_univ _, ?_⟩
      exact (transport f.symm x y).symm.trans
        ((congrArg cls restore).trans (Quotient.out_eq q))

open Classical in
private theorem enumerate (n D : ℕ) (P : ℕ → Prop) (bound : ∀ d, P d → d ≤ D) :
    Nat.card {q : Unlabelled n // q.out.Connected ∧ P q.out.maxDegree} =
      count n D P := by
  let S := fun k => (layer n D k).filter fun q => q.out.Connected ∧ P q.out.maxDegree
  let I := Finset.range (n.choose 2 + 1)
  have hd : (↑I : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro q hi hj
    have hi' := ((mem_layer D i q).mp (Finset.mem_filter.mp hi).1).1
    have hj' := ((mem_layer D j q).mp (Finset.mem_filter.mp hj).1).1
    exact hij (hi'.symm.trans hj')
  have he : (fun q : Unlabelled n => q.out.Connected ∧ P q.out.maxDegree) =
      (fun q => q ∈ I.biUnion S) := by
    funext q
    apply propext
    rw [Finset.mem_biUnion]
    constructor
    · intro h
      refine ⟨q.out.edgeFinset.card, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
        Finset.mem_filter.mpr ⟨(mem_layer _ _ _).mpr ⟨rfl, bound _ h.2⟩, h⟩⟩
      simpa using q.out.card_edgeFinset_le_card_choose_two
    · rintro ⟨k, _, hk⟩
      exact (Finset.mem_filter.mp hk).2
  change Nat.card (Subtype (fun q : Unlabelled n => q.out.Connected ∧ P q.out.maxDegree)) =
    ∑ k ∈ I, (S k).card
  rw [he, ← Finset.card_biUnion hd, Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

end OMA.S_mo_353308_c2

open OMA.S_mo_353308_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_353308_c2.main := by
  intro n D
  exact ⟨enumerate n D (· = D) (fun _ h => le_of_eq h),
    enumerate n D (· ≤ D) (fun _ h => h)⟩
