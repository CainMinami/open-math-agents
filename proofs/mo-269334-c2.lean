import OMAStatements.S_mo_269334_c2

open Finset OMA.S_mo_269334_c2

namespace OMA.S_mo_269334_c2
variable {m n : ℕ} (E : Finset (Fin m × Fin n))

private theorem sound (N : ℕ) (F : Finset (Fin m × Fin n)) (h : F ∈ layer E N) :
    ∃ C : Finset (Finset (Fin m) × Finset (Fin n)),
      C.card ≤ N ∧ F = C.biUnion fun p => p.1 ×ˢ p.2 := by
  induction N generalizing F with
  | zero =>
    simp [layer] at h
    exact ⟨∅, by simp, by simp [h]⟩
  | succ N ih =>
    rw [layer, mem_biUnion] at h
    obtain ⟨G, hg, hr⟩ := h
    obtain ⟨R, hb, rfl⟩ := mem_image.mp hr
    obtain ⟨S, _, rfl⟩ := mem_image.mp hb
    obtain ⟨C, hc, rfl⟩ := ih G hg
    refine ⟨insert (S.image Prod.fst, S.image Prod.snd) C,
      (card_insert_le _ _).trans (Nat.succ_le_succ hc), ?_⟩
    rw [biUnion_insert, union_comm]

private theorem empty_state (N : ℕ) : ∅ ∈ layer E N := by
  induction N with
  | zero => simp [layer]
  | succ N ih =>
    rw [layer, mem_biUnion]
    exact ⟨∅, ih, mem_image.mpr ⟨∅, mem_image.mpr ⟨∅, by simp, by simp⟩, by simp⟩⟩

private theorem shrink (C : Finset (Finset (Fin m) × Finset (Fin n)))
    (N : ℕ) (hc : C.card ≤ N) :
    ∃ G ∈ layer E N, E ∩ (C.biUnion fun p => p.1 ×ˢ p.2) ⊆ G ∧
      G ⊆ C.biUnion fun p => p.1 ×ˢ p.2 := by
  induction C using Finset.induction_on generalizing N with
  | empty => exact ⟨∅, empty_state E N, by simp, by simp⟩
  | @insert p C hp ih =>
    rw [card_insert_of_notMem hp] at hc
    cases N with
    | zero => omega
    | succ N =>
      obtain ⟨G, hg, hlo, hhi⟩ := ih N (Nat.le_of_succ_le_succ hc)
      let S := E ∩ (p.1 ×ˢ p.2)
      let R := S.image Prod.fst ×ˢ S.image Prod.snd
      have hr : R ∈ blocks E :=
        mem_image.mpr ⟨S, mem_powerset.mpr inter_subset_left, rfl⟩
      rw [biUnion_insert]
      refine ⟨G ∪ R, ?_, ?_, ?_⟩
      · rw [layer, mem_biUnion]
        exact ⟨G, hg, mem_image.mpr ⟨R, hr, rfl⟩⟩
      · intro e he
        obtain ⟨he, hu⟩ := mem_inter.mp he
        rcases mem_union.mp hu with h | h
        · have hs : e ∈ S := mem_inter.mpr ⟨he, h⟩
          exact mem_union_right _ (mem_product.mpr
            ⟨mem_image_of_mem Prod.fst hs, mem_image_of_mem Prod.snd hs⟩)
        · exact mem_union_left _ (hlo (mem_inter.mpr ⟨he, h⟩))
      · intro e he
        rcases mem_union.mp he with h | h
        · exact mem_union_right _ (hhi h)
        · obtain ⟨hx, hy⟩ := mem_product.mp h
          obtain ⟨x, hx, ex⟩ := mem_image.mp hx
          obtain ⟨y, hy, ey⟩ := mem_image.mp hy
          apply mem_union_left
          apply mem_product.mpr
          rw [← ex, ← ey]
          exact ⟨(mem_product.mp (mem_inter.mp hx).2).1,
            (mem_product.mp (mem_inter.mp hy).2).2⟩

end OMA.S_mo_269334_c2

theorem OMA.solution : type_of% @OMA.S_mo_269334_c2.main := by
  intro m n N E k
  unfold cost
  constructor
  · intro h
    obtain ⟨F, hf, hk⟩ := (Finset.inf_le_iff (WithTop.coe_lt_top k)).mp h
    obtain ⟨hl, he⟩ := mem_filter.mp hf
    obtain ⟨C, hc, eq⟩ := sound E N F hl
    exact ⟨F, C, he, WithTop.coe_le_coe.mp hk, hc, eq⟩
  · rintro ⟨F, C, he, hk, hc, rfl⟩
    apply (Finset.inf_le_iff (WithTop.coe_lt_top k)).mpr
    obtain ⟨G, hg, hlo, hhi⟩ := shrink E C N hc
    rw [inter_eq_left.mpr he] at hlo
    exact ⟨G, mem_filter.mpr ⟨hg, hlo⟩, WithTop.coe_le_coe.mpr
      ((card_le_card (sdiff_subset_sdiff hhi (Subset.refl E))).trans hk)⟩
