import OMAStatements.S_mo_467259_c2

open OMA.S_mo_467259_c2
open scoped Pointwise

namespace SubgroupEstimate

variable {G : Type} [Group G] [Fintype G]

private theorem doubling {H K : Subgroup G} (h : H < K) :
    Nat.card H * 2 ≤ Nat.card K := by
  have hlt : Nat.card H < Nat.card K :=
    lt_of_not_ge fun he => h.ne (Subgroup.eq_of_le_of_card_ge h.le he)
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le h.le
  rw [hd] at hlt ⊢
  apply Nat.mul_le_mul_left
  by_contra! hd'
  have := Nat.mul_le_mul_left (Nat.card H) (show d ≤ 1 by omega)
  simp only [mul_one] at this
  omega

private theorem generators (H : Subgroup G) :
    ∃ s : Finset G, 1 ∉ s ∧ Subgroup.closure (s : Set G) = H ∧
      2 ^ s.card ≤ Nat.card H := by
  classical
  let A : Set (Subgroup G) := {K | K ≤ H ∧ ∃ s : Finset G, 1 ∉ s ∧
    Subgroup.closure (s : Set G) = K ∧ 2 ^ s.card ≤ Nat.card K}
  have ha : A.Nonempty := by
    refine ⟨⊥, bot_le, ∅, by simp, by simp, ?_⟩
    simp
  obtain ⟨K, ⟨hKH, s, hs, he, hc⟩, hmax⟩ :=
    (Set.toFinite A).exists_maximal ha
  by_cases h : H ≤ K
  · exact ⟨s, hs, he.trans (le_antisymm hKH h), hc.trans (Subgroup.card_le_of_le hKH)⟩
  obtain ⟨x, hx, hxK⟩ := Set.not_subset.mp (show ¬ (H : Set G) ⊆ K from h)
  let L := Subgroup.closure (↑(insert x s : Finset G) : Set G)
  have hxL : x ∈ L := Subgroup.subset_closure (by simp)
  have hKL : K < L := by
    refine lt_of_le_not_ge ?_ (fun hle => hxK (hle hxL))
    rw [← he]
    exact Subgroup.closure_mono (by simp)
  have hLH : L ≤ H := by
    apply (Subgroup.closure_le H).mpr
    rw [Finset.coe_insert]
    exact Set.insert_subset hx ((Subgroup.closure_le H).mp (he.le.trans hKH))
  have hx1 : x ≠ 1 := fun e => hxK (e.symm ▸ K.one_mem)
  have hxs : x ∉ s := fun hm => hxK (he ▸ Subgroup.subset_closure (show x ∈ (s : Set G) from hm))
  have hL : L ∈ A := by
    refine ⟨hLH, insert x s, by simp [hs, Ne.symm hx1], rfl, ?_⟩
    rw [Finset.card_insert_of_notMem hxs, pow_succ]
    exact (Nat.mul_le_mul_right 2 hc).trans (doubling hKL)
  exact (hKL.not_ge (hmax hL hKL.le)).elim

private theorem estimate (S : Set (Subgroup G)) :
    Nat.card (classes G S) ≤ bound (Fintype.card G) := by
  classical
  let U := (Finset.univ : Finset G).erase 1
  let R := Finset.range (Nat.log 2 (Fintype.card G))
  let T := R.biUnion (fun k => U.powersetCard k)
  let f := fun s : Finset G => Subgroup.closure (s : Set G)
  have hall : (Finset.univ : Finset (Subgroup G)) ⊆ insert ⊤ (T.image f) := by
    intro H _
    by_cases h : H = ⊤
    · simp [h]
    obtain ⟨s, hs, he, hc⟩ := generators H
    have hpow := (Nat.mul_le_mul_right 2 hc).trans (doubling (lt_top_iff_ne_top.mpr h))
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, ← pow_succ] at hpow
    have hk := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, ?_, he⟩)
    refine Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_range.mpr hk, ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => hs (e ▸ hx), Finset.mem_univ _⟩, rfl⟩
  calc
    Nat.card (classes G S) ≤ Nat.card S := Nat.card_image_le (Set.toFinite S)
    _ ≤ Nat.card (Subgroup G) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = (Finset.univ : Finset (Subgroup G)).card := by simp [Nat.card_eq_fintype_card]
    _ ≤ (insert ⊤ (T.image f)).card := Finset.card_le_card hall
    _ ≤ (T.image f).card + 1 := Finset.card_insert_le _ _
    _ ≤ T.card + 1 := Nat.add_le_add_right Finset.card_image_le _
    _ ≤ (∑ k ∈ R, (U.powersetCard k).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le _
    _ = bound (Fintype.card G) := by
      simp [U, R, bound, Finset.card_powersetCard, Finset.card_erase_of_mem, add_comm]

end SubgroupEstimate

theorem OMA.solution : type_of% @OMA.S_mo_467259_c2.main := by
  intro G _ _
  exact ⟨SubgroupEstimate.estimate _, fun X _ => SubgroupEstimate.estimate _⟩
