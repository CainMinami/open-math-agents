import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1
import Mathlib

-- Credit: @fullstackzach

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/


/-!
# Stabilizer of a finset

This file defines the stabilizer of a finset of a group as a finset.

## Main declarations

* `Finset.mulStab`: The stabilizer of a **nonempty** finset as a finset.
-/


open Function MulAction
open scoped Pointwise

namespace Finset
variable {ι α : Type*}


section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}

instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

/-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/
def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩

lemma mulStab_subset_div : s.mulStab ⊆ s / s := filter_subset _ _

lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]

lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]

lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]

lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]

@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]

lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty

@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩

protected lemma Nonempty.one_mem_mulStab (h : s.Nonempty) : (1 : α) ∈ s.mulStab :=
  one_mem_mulStab.2 h

lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩

@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩

@[simp]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]

lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab

lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]

lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]

lemma mul_subset_right : s ⊆ t.mulStab → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2

lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]

@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]

lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]

end Group

variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}

lemma mulStab_subset_div_left (ha : a ∈ s) : s.mulStab ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha

lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs

@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _

@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]

lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset

lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]

lemma mul_subset_left : t ⊆ s.mulStab → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right

@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp

@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]

lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]

lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

omit [DecidableEq α] in
lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (s : Set α)) s)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]

lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h

lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb

lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _

lemma card_mulStab_dvd_card (s : Finset α) : #s.mulStab ∣ #s := by
  simpa only [mul_mulStab] using s.card_mulStab_dvd_card_mul_mulStab s

lemma card_mulStab_le_card : #s.mulStab ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact Nat.le_of_dvd hs.card_pos s.card_mulStab_dvd_card

/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.mulStab`. -/
private def fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩

lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp

/-- A version of Lagrange's theorem. -/
lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #((Finset.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp

lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (s * t))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) ↑(s * t))
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

/-- A version of Lagrange's theorem. -/
lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #(((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))
  have image_coe_mul :
    ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (↑(s * t) : Set α))) =
      ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) =
      ((s * t).mulStab ×
        ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) =
    ↑(((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by simp
  have h3 :
    Fintype.card (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
      Fintype.card (((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) *
        ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]

lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
    (t : Finset α) (hst : (s : Set α) ⊆ t.mulStab) : Nat.card s * #((Finset.image ((↑) : α → α ⧸ s) t)) = #t := by
  suffices h : (t : Set α) * s = t by
    simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
  apply Set.Subset.antisymm (Set.Subset.trans (Set.mul_subset_mul_left hst) _)
  · intro x
    rw [Set.mem_mul]
    aesop
  · rw [← coe_mul, mul_mulStab]

lemma mulStab_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
    (hst : (s : Set α) ⊆ t.mulStab) : ((Finset.image ((↑) : α → α ⧸ s) t.mulStab)) = ((Finset.image ((↑) : α → α ⧸ s) t)).mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
  ext x;
  simp only [mem_image, mem_mulStab hti]
  constructor
  · rintro ⟨a, hax⟩
    rw [← hax.2]
    ext z
    simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, hbt, hbaz⟩
      use (b * a)
      rw [← mul_mulStab t]
      refine ⟨mul_mem_mul hbt hax.1, ?_⟩
      rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
    · rintro ⟨b, hbt, hbz⟩
      rw [← hbz, ← mul_mulStab t, mul_comm]
      use a⁻¹ * b
      refine ⟨mul_mem_mul ?_ hbt, by simp⟩
      rw [← mem_coe, coe_mulStab ht]
      aesop
  · intro hx
    have : s ≤ stabilizer α t := by aesop
    obtain ⟨y, hyx⟩ := Quotient.exists_rep x
    refine ⟨y, (mem_mulStab_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
    intros z hzt
    replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
      rw [← hx, ← hyx]
      exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
    have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
    simp only [mem_image] at hyz
    obtain ⟨a, ha, hayz⟩ := hyz
    obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
    subst a
    rw [QuotientGroup.eq, smul_eq_mul] at hayz
    replace : ∃ c ∈ mulStab t, (y • b)⁻¹ * z = c := by aesop
    obtain ⟨c, hct, hcbyz⟩ := this
    rw [inv_mul_eq_iff_eq_mul] at hcbyz
    rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
    exact smul_mem_smul_finset ((mem_mulStab' ht).mp hct hbt)

end Finset

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/


/-!
# Kneser's addition theorem

This file proves Kneser's theorem. This states that `|s + H| + |t + H| - |H| ≤ |s + t|` where `s`,
`t` are finite nonempty sets in a commutative group and `H` is the stabilizer of `s + t`. Further,
if the inequality is strict, then we in fact have `|s + H| + |t + H| ≤ |s + t|`.

## Main declarations

* `Finset.mul_kneser`: Kneser's theorem.
* `Finset.mul_strict_kneser`: Strict Kneser theorem.

## References

* [Imre Ruzsa, *Sumsets and structure*][ruzsa2009]
* Matt DeVos, *A short proof of Kneser's addition theorem*
-/


open Function MulAction
open scoped Pointwise

variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}

namespace Finset

/-! ### Auxiliary results -/

lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst

lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)

lemma mul_aux1
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]

lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose has
  exact subset_trans has hst

lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

/-! ### Kneser's theorem -/

variable (s t)

/-- **Kneser's multiplication theorem**: A lower bound on the size of `s * t` in terms of its
stabilizer. -/
theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  -- We're doing induction on `#(s * t) + #s` generalizing the group. This is a bit tricky
  -- in Lean.
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | h n ih =>
  subst hn
  -- The cases `s = ∅` and `t = ∅` are easily taken care of.
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  -- We distinguish whether `s * t` has trivial stabilizer.
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
    -- now to prove that `#(s * (s * t).mulStab) = #(s * t).mulStab * #(s.image (↑))` and
    -- the analogous statement for `s` and `t` interchanged
    -- this will conclude the proof of the first case immediately
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  -- Simplify the induction hypothesis a bit. We will only need it over `α` from now on.
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  -- If the stabilizer of `C` is trivial, then
  -- `#s + #t - 1 = #(s ∩ t) + #(s ∪ t) - 1 = ≤ #C ≤ #(s * t)`
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  -- temporarily skipping deduction of inequality (2)
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  -- Now we prove inequality (2)
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  -- Now we deduce inequality (3) using the above lemma in addition to the facts that `s * t` is not
  -- convergent and then induction hypothesis applied to `sᵢ` and `tᵢ`
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]

/-- The strict version of **Kneser's multiplication theorem**. If the LHS of `Finset.mul_kneser`
does not equal the RHS, then it is in fact much smaller. -/
lemma mul_strict_kneser (h : #(s * (s * t).mulStab) + #(t * (s * t).mulStab) <
      #(s * t) + #(s * t).mulStab) :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab) ≤ #(s * t) :=
  Nat.le_of_lt_add_of_dvd h
      ((card_mulStab_dvd_card_mul_mulStab _ _).add <| card_mulStab_dvd_card_mul_mulStab _ _) <|
    card_mulStab_dvd_card _

end Finset
namespace KneserAdd
open Finset
open scoped Pointwise
section Transfer

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma image_ofMul_add (X Y : Finset G) :
    (X + Y).image Multiplicative.ofAdd =
      X.image Multiplicative.ofAdd * Y.image Multiplicative.ofAdd := by
  ext z
  simp only [mem_image, mem_add, mem_mul]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, rfl⟩

lemma card_image_ofMul (X : Finset G) : #(X.image Multiplicative.ofAdd) = #X :=
  card_image_of_injective _ Multiplicative.ofAdd.injective

lemma mem_smul_image (m : Multiplicative G) (P : Finset G) (y : Multiplicative G) :
    y ∈ m • P.image Multiplicative.ofAdd ↔
      Multiplicative.toAdd y - Multiplicative.toAdd m ∈ P := by
  rw [mem_smul_finset]
  constructor
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hz
    simpa [smul_eq_mul] using hz
  · intro h
    refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd y - Multiplicative.toAdd m),
      mem_image_of_mem _ h, ?_⟩
    rw [smul_eq_mul]
    apply Multiplicative.toAdd.injective
    simp

/-- Kneser's theorem in additive form, the stabilizer of `A + B` given as a finset. -/
lemma kneser_add (A B Kf : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    (hK : ∀ g, g ∈ Kf ↔ ∀ x, x ∈ A + B ↔ x + g ∈ A + B) :
    #(A + Kf) + #(B + Kf) ≤ #(A + B) + #Kf := by
  have hne : (A.image Multiplicative.ofAdd * B.image Multiplicative.ofAdd).Nonempty :=
    (hA.image _).mul (hB.image _)
  have hst : (A.image Multiplicative.ofAdd * B.image Multiplicative.ofAdd).mulStab =
      Kf.image Multiplicative.ofAdd := by
    ext m
    rw [mem_mulStab hne, ← image_ofMul_add]
    constructor
    · intro hm
      refine mem_image.mpr ⟨Multiplicative.toAdd m, (hK _).mpr fun x => ?_, rfl⟩
      constructor
      · intro hx
        have : Multiplicative.ofAdd (x + Multiplicative.toAdd m) ∈
            m • (A + B).image Multiplicative.ofAdd := by
          rw [mem_smul_image]; simpa using hx
        rw [hm] at this
        obtain ⟨w, hw, he⟩ := mem_image.mp this
        rwa [Multiplicative.ofAdd.injective he] at hw
      · intro hx
        have : Multiplicative.ofAdd (x + Multiplicative.toAdd m) ∈
            (A + B).image Multiplicative.ofAdd := mem_image_of_mem _ hx
        rw [← hm, mem_smul_image] at this
        simpa using this
    · intro hm
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hm
      have hg' := (hK g).mp hg
      ext y
      rw [mem_smul_image]
      constructor
      · intro hy
        have := (hg' _).mp hy
        simp only [toAdd_ofAdd, sub_add_cancel] at this
        exact mem_image.mpr ⟨_, this, ofAdd_toAdd y⟩
      · intro hy
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
        apply (hg' _).mpr
        simpa using hw
  have h := Finset.mul_kneser (s := A.image Multiplicative.ofAdd)
    (t := B.image Multiplicative.ofAdd)
  rw [hst, ← image_ofMul_add, ← image_ofMul_add, ← image_ofMul_add, card_image_ofMul,
    card_image_ofMul, card_image_ofMul, card_image_ofMul] at h
  exact h

end Transfer

end KneserAdd

namespace OMA.OpGLimitingSubsequenceSumsH1

open Finset Polynomial
open scoped BigOperators

section AlternatingMoments

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    (T : Finset α) (hT : T.Nonempty) :
    ∑ S ∈ T.powerset, (-1 : R) ^ S.card = 0 := by
  obtain ⟨x, hx⟩ := hT
  have hTeq : insert x (T.erase x) = T := Finset.insert_erase hx
  have hxnot : x ∉ T.erase x := Finset.notMem_erase x T
  rw [← hTeq, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro S hS
      have hxS : x ∉ S := fun h => hxnot (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem hxS, pow_succ]
      ring
    · intro A hA B hB hAB
      have hxA : x ∉ A := fun h => hxnot (Finset.mem_powerset.mp hA h)
      have hxB : x ∉ B := fun h => hxnot (Finset.mem_powerset.mp hB h)
      simpa [hxA, hxB] using congrArg (fun U : Finset α => U.erase x) hAB
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hS2
    exact hxnot (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x U))

private lemma sum_powerset_filter_mem {α : Type*} [DecidableEq α] {R : Type*} [AddCommMonoid R]
    (T : Finset α) {x : α} (hx : x ∈ T) (F : Finset α → R) :
    ∑ S ∈ T.powerset.filter (fun S => x ∈ S), F S =
      ∑ S ∈ (T.erase x).powerset, F (insert x S) := by
  have hxnot : x ∉ T.erase x := Finset.notMem_erase x T
  refine Finset.sum_nbij' (fun S => S.erase x) (fun S => insert x S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSp, hxS⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_powerset.mpr (Finset.erase_subset_erase x (Finset.mem_powerset.mp hSp))
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_insert_self x S⟩
    exact Finset.insert_subset hx ((Finset.mem_powerset.mp hS).trans (Finset.erase_subset x T))
  · intro S hS
    exact Finset.insert_erase (Finset.mem_filter.mp hS).2
  · intro S hS
    have hxS : x ∉ S := fun h => hxnot (Finset.mem_powerset.mp hS h)
    exact Finset.erase_insert hxS
  · intro S hS
    rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]

private lemma sum_powerset_mul_pow_eq_zero {α : Type*} [DecidableEq α] {R : Type*} [CommRing R] :
    ∀ m : ℕ, ∀ (T : Finset α) (f g : α → R) (k l : ℕ),
      k + l = m → m < T.card →
      ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ k * (∑ i ∈ S, g i) ^ l = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T f g k l hkl hlt
    cases k with
    | zero =>
      cases l with
      | zero =>
        simp only [pow_zero, mul_one]
        exact sum_powerset_neg_one_pow T (Finset.card_pos.mp (by omega))
      | succ l' =>
        have hstep :
            ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ 0 * (∑ i ∈ S, g i) ^ (l' + 1) =
              ∑ i ∈ T, g i * ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
                (-1 : R) ^ S.card * (∑ j ∈ S, g j) ^ l' := by
          calc
            ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ 0 * (∑ i ∈ S, g i) ^ (l' + 1)
                = ∑ S ∈ T.powerset, ∑ i ∈ T,
                    if i ∈ S then g i * ((-1 : R) ^ S.card * (∑ j ∈ S, g j) ^ l') else 0 := by
                  refine Finset.sum_congr rfl fun S hS => ?_
                  have hST : S ⊆ T := Finset.mem_powerset.mp hS
                  have hfilt : T.filter (fun i => i ∈ S) = S := by
                    ext i
                    simp only [Finset.mem_filter]
                    exact ⟨fun h => h.2, fun h => ⟨hST h, h⟩⟩
                  rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, pow_zero, mul_one, pow_succ']
                  ring
            _ = ∑ i ∈ T, ∑ S ∈ T.powerset,
                  if i ∈ S then g i * ((-1 : R) ^ S.card * (∑ j ∈ S, g j) ^ l') else 0 :=
                Finset.sum_comm
            _ = ∑ i ∈ T, g i * ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
                  (-1 : R) ^ S.card * (∑ j ∈ S, g j) ^ l' := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, ← Finset.mul_sum]
        rw [hstep]
        apply Finset.sum_eq_zero
        intro i hi
        rw [sum_powerset_filter_mem T hi]
        have hinner :
            ∑ S ∈ (T.erase i).powerset,
              (-1 : R) ^ (insert i S).card * (∑ j ∈ insert i S, g j) ^ l' = 0 := by
          have hexp : ∀ S ∈ (T.erase i).powerset,
              (-1 : R) ^ (insert i S).card * (∑ j ∈ insert i S, g j) ^ l' =
                ∑ r ∈ Finset.range (l' + 1),
                  (-((l'.choose r : R) * (g i) ^ (l' - r))) *
                    ((-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ 0 * (∑ j ∈ S, g j) ^ r) := by
            intro S hS
            have hiS : i ∉ S := fun h => Finset.notMem_erase i T (Finset.mem_powerset.mp hS h)
            rw [Finset.card_insert_of_notMem hiS, Finset.sum_insert hiS,
              add_comm (g i), add_pow, pow_succ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [pow_zero, mul_one]
            ring
          rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro r hr
          have hrl : r ≤ l' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [← Finset.mul_sum]
          have hz := ih r (by omega) (T.erase i) f g 0 r (by omega)
            (by rw [Finset.card_erase_of_mem hi]; omega)
          rw [hz, mul_zero]
        rw [hinner, mul_zero]
    | succ k' =>
      have hstep :
          ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ (k' + 1) * (∑ i ∈ S, g i) ^ l =
            ∑ i ∈ T, f i * ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
              (-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ k' * (∑ j ∈ S, g j) ^ l := by
        calc
          ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (∑ i ∈ S, f i) ^ (k' + 1) * (∑ i ∈ S, g i) ^ l
              = ∑ S ∈ T.powerset, ∑ i ∈ T,
                  if i ∈ S then f i * ((-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ k' * (∑ j ∈ S, g j) ^ l)
                  else 0 := by
                refine Finset.sum_congr rfl fun S hS => ?_
                have hST : S ⊆ T := Finset.mem_powerset.mp hS
                have hfilt : T.filter (fun i => i ∈ S) = S := by
                  ext i
                  simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨hST h, h⟩⟩
                rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, pow_succ']
                ring
          _ = ∑ i ∈ T, ∑ S ∈ T.powerset,
                if i ∈ S then f i * ((-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ k' * (∑ j ∈ S, g j) ^ l)
                else 0 :=
              Finset.sum_comm
          _ = ∑ i ∈ T, f i * ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
                (-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ k' * (∑ j ∈ S, g j) ^ l := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, ← Finset.mul_sum]
      rw [hstep]
      apply Finset.sum_eq_zero
      intro i hi
      rw [sum_powerset_filter_mem T hi]
      have hinner :
          ∑ S ∈ (T.erase i).powerset,
            (-1 : R) ^ (insert i S).card * (∑ j ∈ insert i S, f j) ^ k' *
              (∑ j ∈ insert i S, g j) ^ l = 0 := by
        have hexp : ∀ S ∈ (T.erase i).powerset,
            (-1 : R) ^ (insert i S).card * (∑ j ∈ insert i S, f j) ^ k' *
              (∑ j ∈ insert i S, g j) ^ l =
              ∑ r ∈ Finset.range (k' + 1), ∑ s ∈ Finset.range (l + 1),
                (-((k'.choose r : R) * (f i) ^ (k' - r) *
                  ((l.choose s : R) * (g i) ^ (l - s)))) *
                  ((-1 : R) ^ S.card * (∑ j ∈ S, f j) ^ r * (∑ j ∈ S, g j) ^ s) := by
          intro S hS
          have hiS : i ∉ S := fun h => Finset.notMem_erase i T (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hiS, Finset.sum_insert hiS, Finset.sum_insert hiS,
            add_comm (f i), add_comm (g i), add_pow, add_pow, pow_succ]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro s hs
        have hrk : r ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.mul_sum]
        have hz := ih (r + s) (by omega) (T.erase i) f g r s rfl
          (by rw [Finset.card_erase_of_mem hi]; omega)
        rw [hz, mul_zero]
      rw [hinner, mul_zero]

end AlternatingMoments

section InterpolationAndSZ

private noncomputable def indPoly {p : ℕ} (u : ZMod p) : Polynomial (ZMod p) :=
  1 - (Polynomial.X - Polynomial.C u) ^ (p - 1)

private lemma eval_indPoly {p : ℕ} [Fact p.Prime] (u r : ZMod p) :
    (indPoly u).eval r = if r = u then 1 else 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  simp only [indPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  by_cases h : r = u
  · subst h
    rw [if_pos rfl, sub_self, zero_pow (by omega), sub_zero]
  · rw [if_neg h, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]

private lemma indPoly_natDegree_lt {p : ℕ} [Fact p.Prime] (u : ZMod p) :
    (indPoly u).natDegree < p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : ((Polynomial.X - Polynomial.C u) ^ (p - 1)).natDegree ≤ p - 1 := by
    calc ((Polynomial.X - Polynomial.C u) ^ (p - 1)).natDegree
        ≤ (p - 1) * (Polynomial.X - Polynomial.C u).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ (by
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp)))
      _ = p - 1 := Nat.mul_one _
  have h2 : (indPoly u).natDegree ≤ p - 1 := by
    unfold indPoly
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) h1)
  omega

private lemma coeff_indPoly_of_ge {p : ℕ} [Fact p.Prime] (u : ZMod p) {i : ℕ} (hi : p ≤ i) :
    (indPoly u).coeff i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((indPoly_natDegree_lt u).trans_le hi)

private lemma coeff_indPoly_formula {p : ℕ} [Fact p.Prime] (u : ZMod p) {i : ℕ} (hi : i < p) :
    (indPoly u).coeff i =
      (if i = 0 then (1 : ZMod p) else 0) -
        ((p - 1).choose i : ZMod p) * (-1 : ZMod p) ^ (p - 1 - i) * u ^ (p - 1 - i) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow :
      (Polynomial.X - Polynomial.C u) ^ (p - 1) =
        ∑ m ∈ Finset.range p,
          Polynomial.C (((p - 1).choose m : ZMod p) * (-1 : ZMod p) ^ (p - 1 - m) *
            u ^ (p - 1 - m)) * Polynomial.X ^ m := by
    rw [sub_eq_add_neg, ← map_neg, add_pow, show p - 1 + 1 = p by omega]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_pow, ← map_natCast Polynomial.C, show (-u) ^ (p - 1 - m) =
      (-1 : ZMod p) ^ (p - 1 - m) * u ^ (p - 1 - m) by rw [neg_eq_neg_one_mul, mul_pow]]
    simp only [map_mul]
    ring
  unfold indPoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, hpow, Polynomial.finsetSum_coeff]
  congr 1
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range p) i]
  simp [hi]

private lemma card_filter_eval_eq_zero_le {p : ℕ} [Fact p.Prime]
    (P : Polynomial (ZMod p)) (hP : P ≠ 0) :
    (Finset.univ.filter (fun x : ZMod p => P.eval x = 0)).card ≤ P.natDegree := by
  classical
  have hsub : Finset.univ.filter (fun x : ZMod p => P.eval x = 0) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))

private theorem prime_bollobas_leader (p t : ℕ) (hp : p.Prime) (ht : t ≤ p - 1)
    (a : Fin (p - 1 + t) → ZMod p × ZMod p)
    (h0 : 0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a) :
    p * (t + 1) - 1 ≤
      (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let ℓ := p - 1 + t
  let c : ZMod p × ZMod p → ZMod p := fun g =>
    ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset.filter (fun S => ∑ i ∈ S, a i = g),
      (-1 : ZMod p) ^ S.card
  have hc0 : c 0 = 1 := by
    have hfilt :
        (Finset.univ : Finset (Fin ℓ)).powerset.filter (fun S => ∑ i ∈ S, a i = 0) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hsum
        by_contra hne
        apply h0
        rw [OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.mem_subseqSums]
        exact ⟨S, Finset.nonempty_iff_ne_empty.mpr hne, hsum⟩
      · rintro rfl
        simp
    dsimp only [c]
    rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero]
  have hcsupp : ∀ g : ZMod p × ZMod p, c g ≠ 0 →
      g ∈ insert 0 (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a) := by
    intro g hcg
    by_cases hg0 : g = 0
    · subst hg0
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hne :
          ((Finset.univ : Finset (Fin ℓ)).powerset.filter (fun S => ∑ i ∈ S, a i = g)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hcg (by dsimp only [c]; rw [hempty, Finset.sum_empty])
      obtain ⟨S, hS⟩ := hne
      have hsum : ∑ i ∈ S, a i = g := (Finset.mem_filter.mp hS).2
      have hSne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        simp at hsum
        exact hg0 hsum.symm
      rw [OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.mem_subseqSums]
      exact ⟨S, hSne, hsum⟩
  have hmom : ∀ k l : ℕ, k + l < ℓ →
      ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ k * v ^ l = 0 := by
    intro k l hkl
    have hpair :
        ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ k * v ^ l =
          ∑ g : ZMod p × ZMod p, c g * g.1 ^ k * g.2 ^ l := by
      rw [Fintype.sum_prod_type]
    rw [hpair]
    have hfib :
        ∑ g : ZMod p × ZMod p, c g * g.1 ^ k * g.2 ^ l =
          ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset,
            (-1 : ZMod p) ^ S.card * (∑ i ∈ S, (a i).1) ^ k * (∑ i ∈ S, (a i).2) ^ l := by
      have hrewrite : ∀ g : ZMod p × ZMod p,
          c g * g.1 ^ k * g.2 ^ l =
            ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset.filter (fun S => ∑ i ∈ S, a i = g),
              (-1 : ZMod p) ^ S.card * (∑ i ∈ S, (a i).1) ^ k * (∑ i ∈ S, (a i).2) ^ l := by
        intro g
        dsimp only [c]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hsum : ∑ i ∈ S, a i = g := (Finset.mem_filter.mp hS).2
        have h1 : ∑ i ∈ S, (a i).1 = g.1 := by
          rw [← Prod.fst_sum, hsum]
        have h2 : ∑ i ∈ S, (a i).2 = g.2 := by
          rw [← Prod.snd_sum, hsum]
        rw [h1, h2]
      simp_rw [hrewrite]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib]
    exact sum_powerset_mul_pow_eq_zero (k + l) Finset.univ (fun i => (a i).1) (fun i => (a i).2)
      k l rfl (by simp only [Finset.card_univ, Fintype.card_fin]; exact hkl)
  let Q : ℕ → Polynomial (ZMod p) := fun j =>
    ∑ u : ZMod p, ∑ v : ZMod p, (c (u, v) * (indPoly v).coeff j) • indPoly u
  have hevalQ : ∀ r s : ZMod p, ∑ j ∈ Finset.range p, (Q j).eval r * s ^ j = c (r, s) := by
    intro r s
    have hstep1 : ∀ j ∈ Finset.range p,
        (Q j).eval r * s ^ j =
          ∑ u : ZMod p, ∑ v : ZMod p,
            c (u, v) * (indPoly u).eval r * ((indPoly v).coeff j * s ^ j) := by
      intro j _
      dsimp only [Q]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range p)]
    have hinner : ∀ u v : ZMod p,
        ∑ j ∈ Finset.range p, c (u, v) * (indPoly u).eval r * ((indPoly v).coeff j * s ^ j) =
          c (u, v) * (if r = u then 1 else 0) * (if s = v then 1 else 0) := by
      intro u v
      rw [← Finset.mul_sum, eval_indPoly u r]
      have hev : ∑ j ∈ Finset.range p, (indPoly v).coeff j * s ^ j = (indPoly v).eval s := by
        rw [Polynomial.eval_eq_sum_range' (indPoly_natDegree_lt v)]
      rw [hev, eval_indPoly v s]
    simp_rw [hinner]
    trans ∑ u : ZMod p, if r = u then c (u, s) else 0
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hru : r = u
      · subst hru
        simp only [if_true, mul_one, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ s]
        simp
      · simp [hru]
    · rw [Finset.sum_ite_eq Finset.univ r]
      simp
  let d := p - 1 - t
  have hcoeffQ : ∀ i j : ℕ, d < i + j → (Q j).coeff i = 0 := by
    intro i j hij
    dsimp only [Q]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
    by_cases hi : i < p
    · by_cases hj : j < p
      · have hterm : ∀ u v : ZMod p,
            c (u, v) * (indPoly v).coeff j * (indPoly u).coeff i =
              ((if i = 0 then (1 : ZMod p) else 0) * (if j = 0 then (1 : ZMod p) else 0)) *
                (c (u, v) * u ^ 0 * v ^ 0) -
              ((if i = 0 then (1 : ZMod p) else 0) *
                ((p - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (p - 1 - j)) *
                (c (u, v) * u ^ 0 * v ^ (p - 1 - j)) -
              (((p - 1).choose i : ZMod p) * (-1 : ZMod p) ^ (p - 1 - i) *
                (if j = 0 then (1 : ZMod p) else 0)) *
                (c (u, v) * u ^ (p - 1 - i) * v ^ 0) +
              (((p - 1).choose i : ZMod p) * (-1 : ZMod p) ^ (p - 1 - i) *
                ((p - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (p - 1 - j)) *
                (c (u, v) * u ^ (p - 1 - i) * v ^ (p - 1 - j)) := by
          intro u v
          rw [coeff_indPoly_formula u hi, coeff_indPoly_formula v hj, pow_zero]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hm00 : ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ 0 * v ^ 0 = 0 :=
          hmom 0 0 (by omega)
        have hm0j : ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ 0 * v ^ (p - 1 - j) = 0 :=
          hmom 0 (p - 1 - j) (by omega)
        have hmi0 : ∑ u : ZMod p, ∑ v : ZMod p, c (u, v) * u ^ (p - 1 - i) * v ^ 0 = 0 :=
          hmom (p - 1 - i) 0 (by omega)
        have hmij : ∑ u : ZMod p, ∑ v : ZMod p,
            c (u, v) * u ^ (p - 1 - i) * v ^ (p - 1 - j) = 0 :=
          hmom (p - 1 - i) (p - 1 - j) (by omega)
        rw [hm00, hm0j, hmi0, hmij]
        ring
      · have hjge : p ≤ j := Nat.le_of_not_lt hj
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        rw [coeff_indPoly_of_ge v hjge, mul_zero, zero_mul]
    · have hige : p ≤ i := Nat.le_of_not_lt hi
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      rw [coeff_indPoly_of_ge u hige, mul_zero]
  have hQzero : ∀ j : ℕ, d < j → Q j = 0 := by
    intro j hj
    ext i
    rw [Polynomial.coeff_zero]
    exact hcoeffQ i j (by omega)
  have hQdeg : ∀ j : ℕ, j ≤ d → (Q j).natDegree ≤ d - j := by
    intro j hj
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    exact hcoeffQ i j (by omega)
  let J := (Finset.range (d + 1)).filter (fun j => Q j ≠ 0)
  have hJne : J.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ j < p, Q j = 0 := by
      intro j hjp
      by_cases hjd : j ≤ d
      · by_contra hne
        have hmem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty j hmem
      · exact hQzero j (by omega)
    have h0eval := hevalQ 0 0
    have hsum0 : ∑ j ∈ Finset.range p, (Q j).eval 0 * (0 : ZMod p) ^ j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hall j (Finset.mem_range.mp hj), Polynomial.eval_zero, zero_mul]
    rw [hsum0] at h0eval
    have h10 : (1 : ZMod p) = 0 := hc0.symm.trans h0eval.symm
    exact one_ne_zero h10
  let j₀ := J.max' hJne
  have hj₀_mem : j₀ ∈ J := Finset.max'_mem J hJne
  have hj₀_le_d : j₀ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1)
  have hj₀_ne : Q j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_above : ∀ j : ℕ, j₀ < j → Q j = 0 := by
    intro j hj
    by_cases hjd : j ≤ d
    · by_contra hne
      have hmem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle := Finset.le_max' J j hmem
      omega
    · exact hQzero j (by omega)
  let Rgood := (Finset.univ : Finset (ZMod p)).filter (fun r => (Q j₀).eval r ≠ 0)
  have hRgood_card : p - (d - j₀) ≤ Rgood.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (fun r => (Q j₀).eval r = 0)
    simp only [Finset.card_univ, ZMod.card] at hpart
    have hzeros := (card_filter_eval_eq_zero_le (Q j₀) hj₀_ne).trans (hQdeg j₀ hj₀_le_d)
    change (Finset.univ.filter (fun r : ZMod p => (Q j₀).eval r = 0)).card + Rgood.card = p at hpart
    omega
  have hSgood_card : ∀ r ∈ Rgood,
      p - j₀ ≤ ((Finset.univ : Finset (ZMod p)).filter (fun s => c (r, s) ≠ 0)).card := by
    intro r hr
    have hQr : (Q j₀).eval r ≠ 0 := (Finset.mem_filter.mp hr).2
    let Py : Polynomial (ZMod p) :=
      ∑ j ∈ Finset.range (j₀ + 1), Polynomial.C ((Q j).eval r) * Polynomial.X ^ j
    have hPy_eval : ∀ s : ZMod p, Py.eval s = c (r, s) := by
      intro s
      rw [← hevalQ r s]
      dsimp only [Py]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hsub : Finset.range (j₀ + 1) ⊆ Finset.range p := Finset.range_mono (by omega)
      refine Finset.sum_subset hsub ?_
      intro j _ hjnot
      have hjgt : j₀ < j := by
        simp only [Finset.mem_range] at hjnot
        omega
      rw [hj₀_above j hjgt, Polynomial.eval_zero, zero_mul]
    have hPy_coeff : Py.coeff j₀ = (Q j₀).eval r := by
      dsimp only [Py]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (Finset.range (j₀ + 1)) j₀]
      simp
    have hPy_ne : Py ≠ 0 := by
      intro hzero
      rw [hzero, Polynomial.coeff_zero] at hPy_coeff
      exact hQr hPy_coeff.symm
    have hPy_deg : Py.natDegree ≤ j₀ := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      dsimp only [Py]
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro m hm
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hm; omega)]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (fun s => c (r, s) = 0)
    simp only [Finset.card_univ, ZMod.card] at hpart
    change (Finset.univ.filter (fun s : ZMod p => c (r, s) = 0)).card +
      (Finset.univ.filter (fun s : ZMod p => c (r, s) ≠ 0)).card = p at hpart
    have hzeros : (Finset.univ.filter (fun s : ZMod p => c (r, s) = 0)).card ≤ j₀ := by
      have heq : Finset.univ.filter (fun s : ZMod p => c (r, s) = 0) =
          Finset.univ.filter (fun s : ZMod p => Py.eval s = 0) := by
        ext s
        simp [hPy_eval s]
      rw [heq]
      exact (card_filter_eval_eq_zero_le Py hPy_ne).trans hPy_deg
    omega
  let supp := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun g => c g ≠ 0)
  have hsupp_card : p * (t + 1) ≤ supp.card := by
    let pairs := Rgood.sigma fun r =>
      (Finset.univ : Finset (ZMod p)).filter (fun s => c (r, s) ≠ 0)
    have hcard_pairs : pairs.card ≤ supp.card := by
      apply Finset.card_le_card_of_injOn (fun x => (x.1, x.2))
      · intro x hx
        have hx' := Finset.mem_sigma.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx'.2).2⟩
      · intro x _ y _ hxy
        cases x
        cases y
        simp only [Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        rfl
    have hsum_le : Rgood.card * (p - j₀) ≤ pairs.card := by
      dsimp only [pairs]
      rw [Finset.card_sigma]
      calc Rgood.card * (p - j₀)
          = ∑ _r ∈ Rgood, (p - j₀) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ r ∈ Rgood, ((Finset.univ : Finset (ZMod p)).filter (fun s => c (r, s) ≠ 0)).card :=
            Finset.sum_le_sum hSgood_card
    have hprod_le : (p - (d - j₀)) * (p - j₀) ≤ Rgood.card * (p - j₀) :=
      Nat.mul_le_mul_right _ hRgood_card
    have halg : p * (t + 1) ≤ (p - (d - j₀)) * (p - j₀) := by
      have h3 : (p : ℤ) * ((t : ℤ) + 1) ≤ ((p : ℤ) - ((d : ℤ) - j₀)) * ((p : ℤ) - j₀) := by
        have hd_eq : (d : ℤ) = (p : ℤ) - 1 - t := by omega
        have hj0_nonneg : (0 : ℤ) ≤ j₀ := Nat.cast_nonneg _
        have hdj_nonneg : (0 : ℤ) ≤ (d : ℤ) - j₀ := by omega
        nlinarith [mul_nonneg hj0_nonneg hdj_nonneg]
      zify [show j₀ ≤ d by omega, show d - j₀ ≤ p by omega, show j₀ ≤ p by omega]
      exact h3
    exact halg.trans (hprod_le.trans (hsum_le.trans hcard_pairs))
  have hsub : supp ⊆ insert 0 (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a) := by
    intro g hg
    exact hcsupp g (Finset.mem_filter.mp hg).2
  have hle := Finset.card_le_card hsub
  have hins := Finset.card_insert_le (0 : ZMod p × ZMod p)
    (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a)
  omega

end InterpolationAndSZ

end OMA.OpGLimitingSubsequenceSumsH1
namespace OMA_T1Dispatch

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

private lemma mem_subseq {ℓ : ℕ} {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : Fin ℓ → G) (I : Finset (Fin ℓ)) (hI : I.Nonempty) :
    (∑ i ∈ I, a i) ∈ subseqSums a := by
  simp only [subseqSums, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨I, ⟨Finset.subset_univ _, hI⟩, rfl⟩

private lemma case_n2_t1 (a : Fin 2 → ZMod 2 × ZMod 2) (h0 : 0 ∉ subseqSums a) :
    3 ≤ (subseqSums a).card := by
  have ha0 : a 0 ∈ subseqSums a := by
    simpa using mem_subseq a {0} (Finset.singleton_nonempty 0)
  have ha1 : a 1 ∈ subseqSums a := by
    simpa using mem_subseq a {1} (Finset.singleton_nonempty 1)
  have ha01 : a 0 + a 1 ∈ subseqSums a := by
    have h := mem_subseq a ({0, 1} : Finset (Fin 2)) ⟨0, by simp⟩
    rwa [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at h
  have hne0 : a 0 ≠ 0 := fun heq => h0 (heq ▸ ha0)
  have hne1 : a 1 ≠ 0 := fun heq => h0 (heq ▸ ha1)
  have hne01 : a 0 + a 1 ≠ 0 := fun heq => h0 (heq ▸ ha01)
  have h01 : a 0 ≠ a 1 := by
    intro heq
    apply hne01
    rw [heq]
    ext <;> simp [CharTwo.add_self_eq_zero]
  have h0_01 : a 0 ≠ a 0 + a 1 := fun heq => hne1 (by simpa using heq.symm)
  have h1_01 : a 1 ≠ a 0 + a 1 := fun heq => hne0 (by
    have := congrArg (fun x => x - a 1) heq; simpa using this.symm)
  have hsub : ({a 0, a 1, a 0 + a 1} : Finset (ZMod 2 × ZMod 2)) ⊆ subseqSums a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  calc 3 = ({a 0, a 1, a 0 + a 1} : Finset (ZMod 2 × ZMod 2)).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h1_01]
        · simp [h01, h0_01]
    _ ≤ (subseqSums a).card := Finset.card_le_card hsub

private lemma add_self_ne_zero_mod3 {x : ZMod 3 × ZMod 3} (hx : x ≠ 0) : x + x ≠ 0 := by
  intro h
  apply hx
  rcases x with ⟨u, v⟩
  simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at h ⊢
  revert u v h
  decide

private lemma three_add_eq_zero_mod3 (x : ZMod 3 × ZMod 3) : x + x + x = 0 := by
  rcases x with ⟨u, v⟩
  simp only [Prod.mk_add_mk, Prod.mk_eq_zero]
  revert u v
  decide

private lemma case_n3_t1 (a : Fin 3 → ZMod 3 × ZMod 3) (h0 : 0 ∉ subseqSums a) :
    5 ≤ (subseqSums a).card := by
  have hm : ∀ (I : Finset (Fin 3)), I.Nonempty → (∑ i ∈ I, a i) ∈ subseqSums a :=
    fun I hI => mem_subseq a I hI
  have s0 : a 0 ∈ subseqSums a := by simpa using hm {0} ⟨0, by simp⟩
  have s1 : a 1 ∈ subseqSums a := by simpa using hm {1} ⟨1, by simp⟩
  have s2 : a 2 ∈ subseqSums a := by simpa using hm {2} ⟨2, by simp⟩
  have s01 : a 0 + a 1 ∈ subseqSums a := by
    simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using hm {0, 1} ⟨0, by simp⟩
  have s02 : a 0 + a 2 ∈ subseqSums a := by
    simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using hm {0, 2} ⟨0, by simp⟩
  have s12 : a 1 + a 2 ∈ subseqSums a := by
    simpa [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hm {1, 2} ⟨1, by simp⟩
  have s012 : a 0 + a 1 + a 2 ∈ subseqSums a := by
    have h := hm ({0, 1, 2} : Finset (Fin 3)) ⟨0, by simp⟩
    have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), a i = a 0 + a 1 + a 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      abel
    rwa [hsum] at h
  have ne0 : a 0 ≠ 0 := fun e => h0 (e ▸ s0)
  have ne1 : a 1 ≠ 0 := fun e => h0 (e ▸ s1)
  have ne2 : a 2 ≠ 0 := fun e => h0 (e ▸ s2)
  have ne01 : a 0 + a 1 ≠ 0 := fun e => h0 (e ▸ s01)
  have ne02 : a 0 + a 2 ≠ 0 := fun e => h0 (e ▸ s02)
  have ne12 : a 1 + a 2 ≠ 0 := fun e => h0 (e ▸ s12)
  have ne012 : a 0 + a 1 + a 2 ≠ 0 := fun e => h0 (e ▸ s012)
  have check5 : ∀ x₁ x₂ x₃ x₄ x₅ : ZMod 3 × ZMod 3,
      x₁ ∈ subseqSums a → x₂ ∈ subseqSums a → x₃ ∈ subseqSums a →
      x₄ ∈ subseqSums a → x₅ ∈ subseqSums a →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₁ ≠ x₅ →
      x₂ ≠ x₃ → x₂ ≠ x₄ → x₂ ≠ x₅ →
      x₃ ≠ x₄ → x₃ ≠ x₅ → x₄ ≠ x₅ →
      5 ≤ (subseqSums a).card := by
    intro x₁ x₂ x₃ x₄ x₅ h₁ h₂ h₃ h₄ h₅ d12 d13 d14 d15 d23 d24 d25 d34 d35 d45
    have hsub : ({x₁, x₂, x₃, x₄, x₅} : Finset (ZMod 3 × ZMod 3)) ⊆ subseqSums a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    calc 5 = ({x₁, x₂, x₃, x₄, x₅} : Finset (ZMod 3 × ZMod 3)).card := by
          simp [Finset.card_insert_of_notMem, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45]
      _ ≤ (subseqSums a).card := Finset.card_le_card hsub
  by_cases h01 : a 0 = a 1
  · have h2_ne_0 : a 2 ≠ a 0 := by
      intro e; apply ne012; rw [← h01, e]; exact three_add_eq_zero_mod3 (a 0)
    have h2_ne_01 : a 2 ≠ a 0 + a 1 := by
      intro e; apply ne02; rw [e, ← h01, ← add_assoc]; exact three_add_eq_zero_mod3 (a 0)
    apply check5 (a 0) (a 0 + a 1) (a 2) (a 0 + a 2) (a 0 + a 1 + a 2) s0 s01 s2 s02 s012
    · intro e; exact ne1 (by simpa using e.symm)
    · exact h2_ne_0.symm
    · intro e; exact ne2 (by simpa using e.symm)
    · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
        _ = 0 := by rw [← e]; abel
    · exact h2_ne_01.symm
    · intro e; apply h2_ne_0; rw [← h01] at e; exact (add_left_cancel e).symm
    · intro e; exact ne2 (by simpa using e.symm)
    · intro e; exact ne0 (by calc a 0 = (a 0 + a 2) - a 2 := by abel
        _ = 0 := by rw [← e]; abel)
    · intro e; apply ne01; calc a 0 + a 1 = (a 0 + a 1 + a 2) - a 2 := by abel
        _ = 0 := by rw [← e]; abel
    · intro e; apply ne1; calc a 1 = (a 0 + a 1 + a 2) - (a 0 + a 2) := by abel
        _ = 0 := by rw [← e]; abel
  · by_cases h02 : a 0 = a 2
    · have h1_ne_02 : a 1 ≠ a 0 + a 2 := by
        intro e; apply ne01; rw [e, ← h02, ← add_assoc]; exact three_add_eq_zero_mod3 (a 0)
      apply check5 (a 0) (a 0 + a 2) (a 1) (a 0 + a 1) (a 0 + a 1 + a 2) s0 s02 s1 s01 s012
      · intro e; exact ne2 (by simpa using e.symm)
      · exact h01
      · intro e; exact ne1 (by simpa using e.symm)
      · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
          _ = 0 := by rw [← e]; abel
      · exact h1_ne_02.symm
      · intro e; exact h01 (by rw [← h02] at e; exact add_left_cancel e)
      · intro e; apply ne1; calc a 1 = (a 0 + a 1 + a 2) - (a 0 + a 2) := by abel
          _ = 0 := by rw [← e]; abel
      · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
          _ = 0 := by rw [← e]; abel)
      · intro e; apply ne02; calc a 0 + a 2 = (a 0 + a 1 + a 2) - a 1 := by abel
          _ = 0 := by rw [← e]; abel
      · intro e; exact ne2 (by simpa using e.symm)
    · by_cases h12 : a 1 = a 2
      · have h0_ne_12 : a 0 ≠ a 1 + a 2 := by
          intro e; apply ne01; rw [e, ← h12]; exact three_add_eq_zero_mod3 (a 1)
        apply check5 (a 1) (a 1 + a 2) (a 0) (a 0 + a 1) (a 0 + a 1 + a 2) s1 s12 s0 s01 s012
        · intro e; exact ne2 (by simpa using e.symm)
        · exact Ne.symm h01
        · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
            _ = 0 := by rw [← e]; abel)
        · intro e; apply ne02; calc a 0 + a 2 = (a 0 + a 1 + a 2) - a 1 := by abel
            _ = 0 := by rw [← e]; abel
        · exact h0_ne_12.symm
        · intro e; exact h01 (by
            have h' : a 1 + a 1 = a 0 + a 1 := by rwa [← h12] at e
            exact (add_right_cancel h').symm)
        · intro e; apply ne0; calc a 0 = (a 0 + a 1 + a 2) - (a 1 + a 2) := by abel
            _ = 0 := by rw [← e]; abel
        · intro e; exact ne1 (by simpa using e.symm)
        · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
            _ = 0 := by rw [← e]; abel
        · intro e; exact ne2 (by simpa using e.symm)
      · by_cases h2_01 : a 2 = a 0 + a 1
        · have h0_ne_12 : a 0 ≠ a 1 + a 2 := by
            intro e; rw [h2_01] at e
            apply add_self_ne_zero_mod3 ne1
            calc a 1 + a 1 = (a 1 + (a 0 + a 1)) - a 0 := by abel
              _ = 0 := by rw [← e]; abel
          have h1_ne_02 : a 1 ≠ a 0 + a 2 := by
            intro e; rw [h2_01] at e
            apply add_self_ne_zero_mod3 ne0
            calc a 0 + a 0 = (a 0 + (a 0 + a 1)) - a 1 := by abel
              _ = 0 := by rw [← e]; abel
          have h02_ne_12 : a 0 + a 2 ≠ a 1 + a 2 := fun e => h01 (add_right_cancel e)
          apply check5 (a 0) (a 1) (a 0 + a 1) (a 0 + a 2) (a 1 + a 2) s0 s1 s01 s02 s12
          · exact h01
          · intro e; exact ne1 (by simpa using e.symm)
          · intro e; exact ne2 (by simpa using e.symm)
          · exact h0_ne_12
          · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
              _ = 0 := by rw [← e]; abel)
          · exact h1_ne_02
          · intro e; exact ne2 (by simpa using e.symm)
          · intro e; exact h12 (add_left_cancel e)
          · intro e; exact h02 (by
              have h' : a 0 + a 1 = a 2 + a 1 := by rw [add_comm (a 1) (a 2)] at e; exact e
              exact add_right_cancel h')
          · exact h02_ne_12
        · apply check5 (a 0) (a 1) (a 2) (a 0 + a 1) (a 0 + a 1 + a 2) s0 s1 s2 s01 s012
          · exact h01
          · exact h02
          · intro e; exact ne1 (by simpa using e.symm)
          · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
              _ = 0 := by rw [← e]; abel
          · exact h12
          · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
              _ = 0 := by rw [← e]; abel)
          · intro e; apply ne02; calc a 0 + a 2 = (a 0 + a 1 + a 2) - a 1 := by abel
              _ = 0 := by rw [← e]; abel
          · exact h2_01
          · intro e; apply ne01; calc a 0 + a 1 = (a 0 + a 1 + a 2) - a 2 := by abel
              _ = 0 := by rw [← e]; abel
          · intro e; exact ne2 (by simpa using e.symm)

/-- `t = 1` for `n ≥ 4`: every zero-free sequence of length `n` in `ℤ_n²` has at least
`2n - 1` distinct nonempty subsequence sums. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a : Fin (n - 1 + 1) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 2 - 1 ≤ (subseqSums a).card

/-- `t = 2` (Gao–Li–Peng–Sun 2008): every zero-free sequence of length `n + 1` in `ℤ_n²`
(`n ≥ 3`) has at least `3n - 1` distinct nonempty subsequence sums. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : Fin (n - 1 + 2) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 3 - 1 ≤ (subseqSums a).card

/-- `t = 3` (Yuan 2009): every zero-free sequence of length `n + 2` in `ℤ_n²`
(`n ≥ 4`) has at least `4n - 1` distinct nonempty subsequence sums. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a : Fin (n - 1 + 3) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 4 - 1 ≤ (subseqSums a).card

/-- `t = 4`: every zero-free sequence of length `n + 3` in `ℤ_n²`
(`n ≥ 5`) has at least `5n - 1` distinct nonempty subsequence sums. -/
def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ a : Fin (n - 1 + 4) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 5 - 1 ≤ (subseqSums a).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.H2 := by
  intro h1 h2 h3 h4 n t ht1 ht4 htn a h0
  have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hn2 : 2 ≤ n := by omega
    by_cases h2n : n = 2
    · subst h2n; exact case_n2_t1 a h0
    · by_cases h3n : n = 3
      · subst h3n; exact case_n3_t1 a h0
      · exact h1 n (by omega) a h0
  · exact h2 n (by omega) a h0
  · exact h3 n (by omega) a h0
  · exact h4 n (by omega) a h0

end OMA_T1Dispatch
namespace OMA_T1Main
section

open Finset OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [DecidableEq G] (a : ι → G) (s : Finset ι)

-- Include the empty sum in the induction.
private def sums : Finset G :=
  s.powerset.image fun t => ∑ i ∈ t, a i

private def free : Prop :=
  ∀ t : Finset ι, t.Nonempty → ∑ i ∈ t, a i ≠ 0

private lemma mem_sums {x : G} : x ∈ sums a s ↔ ∃ t ⊆ s, ∑ i ∈ t, a i = x := by
  simp [sums]

private lemma empty_sum : 0 ∈ sums a s :=
  (mem_sums a s).2 ⟨∅, by simp⟩

-- Only the full index set gives the total sum.
private lemma below (hf : free a) {t : Finset ι} (ht : t ⊂ s) :
    ∑ i ∈ t, a i ∈ (sums a s).erase (∑ i ∈ s, a i) :=
  mem_erase.2 ⟨fun h => hf _ (sdiff_nonempty.2 ht.2) (right_eq_add.1 (h.trans (sum_sdiff ht.1).symm)),
    (mem_sums a s).2 ⟨t, ht.1, rfl⟩⟩

private lemma drop_one (hf : free a) {i : ι} (hi : i ∈ s) :
    sums a (s.erase i) ⊆ (sums a s).erase (∑ i ∈ s, a i) :=
  image_subset_iff.2 fun t ht => below a s hf ((mem_powerset.1 ht).trans_ssubset (erase_ssubset hi))

private lemma include_one (hf : free a) {i : ι} (hi : i ∈ s) :
    (sums a (s.erase i)).image (· + a i) ⊆ (sums a s).erase 0 :=
  image_subset_iff.2 fun x hx => by
    obtain ⟨t, ht, rfl⟩ := (mem_sums a _).1 hx
    obtain ⟨hts, hit⟩ := subset_erase.1 ht
    rw [add_comm, ← sum_insert hit]
    exact mem_erase.2 ⟨hf _ (insert_nonempty _ _), (mem_sums a s).2 ⟨_, insert_subset hi hts, rfl⟩⟩

private lemma basic (hf : free a) : #s + 1 ≤ #(sums a s) :=
  s.strongInductionOn fun s ih => by
    obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
    · simp [sums]
    exact (card_erase_add_one hi ▸ ih _ (erase_ssubset hi)).trans_lt
      ((card_le_card (drop_one a s hf hi)).trans_lt (card_erase_lt_of_mem ((mem_sums a s).2 ⟨s, by simp⟩)))

-- If every deletion costs just one sum, the proper sums translate to the
-- nonempty sums by every term. The difference of any two terms is a period.
private lemma tight (hf : free a) (ht : ∀ i ∈ s, #(sums a s) ≤ #(sums a (s.erase i)) + 1)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : a i = a j := by
  let A := (sums a s).erase (∑ i ∈ s, a i)
  have shift (k) (hk : k ∈ s) : A.image (· + a k) = (sums a s).erase 0 := by
    have := ht k hk
    have : sums a (s.erase k) = A := eq_of_subset_of_card_le (drop_one a s hf hk)
      ((card_erase_of_mem ((mem_sums a s).2 ⟨s, by simp⟩)).trans_le (by omega))
    rw [← this]
    exact eq_of_subset_of_card_le (include_one a s hf hk) (by
      rw [card_erase_of_mem (empty_sum a s), card_image_of_injective _ (add_left_injective _)]
      omega)
  have step (x) (hx : x ∈ A) : x + a i - a j ∈ A := by
    obtain ⟨y, hy, he⟩ := mem_image.1 (shift j hj ▸ shift i hi ▸ mem_image_of_mem (· + a i) hx)
    simpa [← he] using hy
  obtain ⟨t, hts, he⟩ := (mem_sums a s).1 (mem_erase.1 (zero_add (a i) ▸ step 0
    (mem_erase.2 ⟨(hf s ⟨i, hi⟩).symm, empty_sum a s⟩))).2
  obtain rfl | hne := t.eq_empty_or_nonempty
  · simpa [sub_eq_zero] using he.symm
  have := step _ (below a s hf (sdiff_ssubset hts hne))
  rw [add_sub_assoc, ← he, sum_sdiff hts] at this
  exact (notMem_erase _ _ this).elim

-- Small growth forces containment in a cyclic subgroup.
private lemma growth {n : ℕ} (a : ι → ZMod n × ZMod n) (hf : free a) :
    2 * #s ≤ #(sums a s) ∨ ∃ g, ∀ i ∈ s, a i ∈ ZMod n ∙ g :=
  s.strongInductionOn fun s ih => by
    by_cases ht : ∀ i ∈ s, #(sums a s) ≤ #(sums a (s.erase i)) + 1
    · obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
      · simp
      exact .inr ⟨a i, fun j hj => tight a s hf ht hi hj ▸ Submodule.mem_span_singleton_self _⟩
    obtain ⟨i, hi, hlt⟩ := not_forall₂.1 ht
    have := card_erase_add_one hi
    obtain h | ⟨g, h⟩ := ih _ (erase_ssubset hi)
    · left
      omega
    by_cases hi' : a i ∈ ZMod n ∙ g
    · exact .inr ⟨g, fun j hj => if hji : j = i then hji ▸ hi' else h j (mem_erase.2 ⟨hji, hj⟩)⟩
    -- Removing i leaves sums in a subgroup, disjoint from its translate by a i.
    left
    have hB : ∀ x ∈ sums a (s.erase i), x ∈ ZMod n ∙ g := fun x hx => by
      obtain ⟨t, ht, rfl⟩ := (mem_sums a _).1 hx
      exact sum_mem fun j hj => h j (ht hj)
    have := card_le_card (union_subset ((drop_one a s hf hi).trans (erase_subset _ _))
      ((include_one a s hf hi).trans (erase_subset _ _)))
    rw [card_union_of_disjoint (disjoint_left.2 fun x hx hy => ?_),
      card_image_of_injective _ (add_left_injective _)] at this
    · have := basic a (s.erase i) hf
      omega
    obtain ⟨y, hz, rfl⟩ := mem_image.1 hy
    exact hi' (by simpa using sub_mem (hB _ hx) (hB _ hz))

theorem t1_ge4 : OMA_T1Dispatch.H1 := by
  intro n hn a h0
  have : sums a univ ⊆ insert 0 (subseqSums a) := image_subset_iff.2 fun t _ =>
    mem_insert.2 (t.eq_empty_or_nonempty.imp (fun h => by simp [h]) fun h =>
      mem_image_of_mem _ (by simp [h]))
  have := (card_le_card this).trans (card_insert_le _ _)
  have := card_fin (n - 1 + 1)
  simp [subseqSums] at h0
  obtain h | ⟨g, h⟩ := growth univ a h0
  · omega
  have : NeZero n := ⟨by omega⟩
  have : sums a univ ⊆ (univ : Finset (ZMod n)).image (· • g) := image_subset_iff.2 fun t _ => by
    simpa [Submodule.mem_span_singleton] using sum_mem (t := t) fun i _ => h i (mem_univ _)
  have := ((card_le_card this).trans card_image_le).trans_eq (ZMod.card n)
  have := basic a univ h0
  omega

end
end OMA_T1Main

open Finset DirectSum
open scoped Pointwise

namespace H3Proof

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

/-- Subsequence sums restricted to a finset of indices -/
def subseqSumsOn {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : Finset ι) (a : ι → G) : Finset G :=
  (S.powerset.filter Finset.Nonempty).image fun I => ∑ i ∈ I, a i

lemma subseqSums_eq_subseqSumsOn {G : Type*} [AddCommMonoid G] [DecidableEq G] {ℓ : ℕ}
    (a : Fin ℓ → G) : subseqSums a = subseqSumsOn Finset.univ a := rfl

lemma mem_subseqSums_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] {ℓ : ℕ}
    (a : Fin ℓ → G) (x : G) :
    x ∈ subseqSums a ↔ ∃ I : Finset (Fin ℓ), I.Nonempty ∧ ∑ i ∈ I, a i = x := by
  simp [subseqSums]

lemma mem_subseqSumsOn_iff {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : Finset ι) (a : ι → G) (x : G) :
    x ∈ subseqSumsOn S a ↔ ∃ I ⊆ S, I.Nonempty ∧ ∑ i ∈ I, a i = x := by
  simp [subseqSumsOn, and_assoc]

lemma subseqSumsOn_mono {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S T : Finset ι} (hST : S ⊆ T) (a : ι → G) :
    subseqSumsOn S a ⊆ subseqSumsOn T a := by
  intro x hx
  rw [mem_subseqSumsOn_iff] at hx ⊢
  rcases hx with ⟨I, hIS, hne, rfl⟩
  exact ⟨I, hIS.trans hST, hne, rfl⟩

/-- Prefix sums give at least k distinct subsequence sums for any zero-free sequence of length k -/
lemma card_subseqSums_ge_length {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin k → G) (h0 : 0 ∉ subseqSums a) : k ≤ (subseqSums a).card := by
  let f : Fin k → G := fun m => ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.1 ≤ m.1), a i
  have hf_mem : ∀ m : Fin k, f m ∈ subseqSums a := by
    intro m
    rw [mem_subseqSums_iff]
    exact ⟨Finset.univ.filter (fun j : Fin k => j.1 ≤ m.1), ⟨m, by simp⟩, rfl⟩
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    by_contra hne
    have hlt : ∀ p q : Fin k, p.1 < q.1 → f p ≠ f q := by
      intro p q hpq hfpq
      let I₁ := Finset.univ.filter (fun j : Fin k => j.1 ≤ p.1)
      let I₂ := Finset.univ.filter (fun j : Fin k => j.1 ≤ q.1)
      have hsub : I₁ ⊆ I₂ := by
        intro j hj
        simp only [I₁, I₂, mem_filter, mem_univ, true_and] at hj ⊢
        omega
      have hne_diff : (I₂ \ I₁).Nonempty := by
        refine ⟨q, mem_sdiff.mpr ?_⟩
        simp only [I₁, I₂, mem_filter, mem_univ, true_and, not_le]
        exact ⟨le_rfl, hpq⟩
      have hsum : ∑ i ∈ I₂ \ I₁, a i = 0 := by
        have h1 : ∑ i ∈ I₂ \ I₁, a i + ∑ i ∈ I₁, a i = ∑ i ∈ I₂, a i :=
          Finset.sum_sdiff hsub
        have h2 : ∑ i ∈ I₁, a i = ∑ i ∈ I₂, a i := hfpq
        rw [h2] at h1
        simpa using h1
      exact h0 ((mem_subseqSums_iff a 0).mpr ⟨I₂ \ I₁, hne_diff, hsum⟩)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hlt m₁ m₂ h heq
    · exact hlt m₂ m₁ h heq.symm
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (subseqSums a).card := Finset.card_le_card (by
        intro x hx
        rcases mem_image.mp hx with ⟨m, _, rfl⟩
        exact hf_mem m)

lemma card_subseqSumsOn_ge_card {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (S : Finset ι) (a : ι → G) (h0 : 0 ∉ subseqSumsOn S a) :
    S.card ≤ (subseqSumsOn S a).card := by
  let e := S.equivFin
  let b : Fin S.card → G := fun i => a (e.symm i).1
  have hsub : subseqSums b = subseqSumsOn S a := by
    ext x
    rw [mem_subseqSums_iff, mem_subseqSumsOn_iff]
    constructor
    · rintro ⟨I, hne, rfl⟩
      refine ⟨I.image (fun i => (e.symm i).1), ?_, hne.image _, ?_⟩
      · intro y hy
        rcases mem_image.mp hy with ⟨i, _, rfl⟩
        exact (e.symm i).2
      · rw [Finset.sum_image]
        intro i _ j _ hij
        exact e.symm.injective (Subtype.ext hij)
    · rintro ⟨I, hIS, hne, rfl⟩
      let J : Finset (Fin S.card) := (I.attach.image fun x => e ⟨x.1, hIS x.2⟩)
      refine ⟨J, ?_, ?_⟩
      · rcases hne with ⟨y, hy⟩
        exact ⟨e ⟨y, hIS hy⟩, mem_image.mpr ⟨⟨y, hy⟩, mem_attach _ _, rfl⟩⟩
      · rw [Finset.sum_image]
        · simp only [b, Equiv.symm_apply_apply]
          exact Finset.sum_attach I a
        · intro x _ y _ hxy
          have hsub_eq : (⟨x.1, hIS x.2⟩ : S) = ⟨y.1, hIS y.2⟩ := e.injective hxy
          exact Subtype.ext (congrArg (Subtype.val : S → ι) hsub_eq)
  rw [← hsub]
  exact card_subseqSums_ge_length b (hsub.symm ▸ h0)

/-- Trivial Davenport bound for any finite group: zero-free sequence has length < |G| -/
lemma length_lt_card_of_zero_free {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (a : Fin k → G) (h0 : 0 ∉ subseqSums a) : k < Fintype.card G := by
  have h1 : k ≤ (subseqSums a).card := card_subseqSums_ge_length a h0
  have h2 : (subseqSums a).card < Fintype.card G := by
    have hsub : subseqSums a ⊆ Finset.univ.erase 0 := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => h0 (h ▸ hx), mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ] at hle
    have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    omega
  omega

/-- Equiv preserves subseqSums -/
lemma subseqSums_comp_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] {k : ℕ} (e : G ≃+ H) (a : Fin k → G) :
    subseqSums (e ∘ a) = (subseqSums a).image e := by
  ext y
  simp only [mem_subseqSums_iff, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨I, hne, hsum⟩
    refine ⟨∑ i ∈ I, a i, ⟨I, hne, rfl⟩, ?_⟩
    rw [map_sum, hsum]
  · rintro ⟨x, ⟨I, hne, rfl⟩, rfl⟩
    exact ⟨I, hne, (map_sum e a I).symm⟩

lemma zero_notMem_subseqSums_comp_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] {k : ℕ} (e : G ≃+ H) (a : Fin k → G) :
    0 ∉ subseqSums (e ∘ a) ↔ 0 ∉ subseqSums a := by
  rw [subseqSums_comp_addEquiv, mem_image]
  constructor
  · intro h h0
    exact h ⟨0, h0, map_zero e⟩
  · intro h ⟨x, hx, hex⟩
    have hx0 : x = 0 := e.injective (hex.trans (map_zero e).symm)
    exact h (hx0 ▸ hx)

lemma card_subseqSums_comp_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] {k : ℕ} (e : G ≃+ H) (a : Fin k → G) :
    (subseqSums (e ∘ a)).card = (subseqSums a).card := by
  rw [subseqSums_comp_addEquiv, Finset.card_image_of_injective _ e.injective]

/-- Restricting a sequence to an AddSubgroup containing its range -/
lemma subseqSums_restrict {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (H : AddSubgroup G) (a : Fin k → G) (ha : ∀ i, a i ∈ H) :
    (subseqSums (fun i => (⟨a i, ha i⟩ : H))).image Subtype.val = subseqSums a := by
  ext y
  simp only [mem_image, mem_subseqSums_iff]
  constructor
  · rintro ⟨x, ⟨I, hne, rfl⟩, rfl⟩
    exact ⟨I, hne, by simp⟩
  · rintro ⟨I, hne, rfl⟩
    exact ⟨∑ i ∈ I, (⟨a i, ha i⟩ : H), ⟨I, hne, rfl⟩, by simp⟩

lemma zero_notMem_subseqSums_snoc {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin k → G) (y : G) (h0 : 0 ∉ subseqSums a) (hy0 : y ≠ 0) (hy : y ∉ subseqSums a) :
    0 ∉ subseqSums (Fin.snoc (α := fun _ => G) a (-y)) := by
  intro h
  rw [mem_subseqSums_iff] at h
  rcases h with ⟨I, hne, hsum⟩
  by_cases hlast : Fin.last k ∈ I
  · let J : Finset (Fin k) := Finset.univ.filter fun j => j.castSucc ∈ I
    have hsplit : ∑ i ∈ I, Fin.snoc (α := fun _ => G) a (-y) i = (∑ j ∈ J, a j) + (-y) := by
      rw [← Finset.add_sum_erase _ _ hlast, Fin.snoc_last, add_comm]
      congr 1
      have himg : I.erase (Fin.last k) = J.image Fin.castSucc := by
        ext x
        simp only [mem_erase, mem_image, J, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hne', hx⟩
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne'
          exact ⟨j, hx, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Fin.castSucc_ne_last j, hj⟩
      rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective k h)]
      apply Finset.sum_congr rfl
      intro j _
      simp [Fin.snoc_castSucc]
    rw [hsplit] at hsum
    by_cases hJ : J.Nonempty
    · have hy_eq : ∑ j ∈ J, a j = y := by
        have := eq_neg_of_add_eq_zero_left hsum
        simpa using this
      exact hy ((mem_subseqSums_iff a y).mpr ⟨J, hJ, hy_eq⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.sum_empty, zero_add, neg_eq_zero] at hsum
      exact hy0 hsum
  · let J : Finset (Fin k) := Finset.univ.filter fun j => j.castSucc ∈ I
    have himg : I = J.image Fin.castSucc := by
      ext x
      simp only [mem_image, J, mem_filter, mem_univ, true_and]
      constructor
      · intro hx
        have hne' : x ≠ Fin.last k := fun he => hlast (he ▸ hx)
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne'
        exact ⟨j, hx, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact hj
    have hJ : J.Nonempty := by
      rcases hne with ⟨x, hx⟩
      rw [himg, mem_image] at hx
      rcases hx with ⟨j, hj, _⟩
      exact ⟨j, hj⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective k h)] at hsum
    have hsum' : ∑ j ∈ J, a j = 0 := by
      simpa [Fin.snoc_castSucc] using hsum
    exact h0 ((mem_subseqSums_iff a 0).mpr ⟨J, hJ, hsum'⟩)

/-- Dropping index i: Sigma(S \ {g_i}) is contained in A and in A - g_i -/
lemma subseqSums_succAbove_subset_inter {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin (k + 1) → G) (i : Fin (k + 1)) :
    subseqSums (a ∘ i.succAbove) ⊆ ((-a i) +ᵥ subseqSums a) ∩ subseqSums a := by
  intro x hx
  rw [mem_subseqSums_iff] at hx
  rcases hx with ⟨I, hne, rfl⟩
  have h1 : (∑ j ∈ I, a (i.succAbove j)) ∈ subseqSums a := by
    rw [mem_subseqSums_iff]
    refine ⟨I.image i.succAbove, hne.image _, ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
  have h2 : (∑ j ∈ I, a (i.succAbove j)) ∈ (-a i) +ᵥ subseqSums a := by
    rw [Finset.mem_vadd_finset]
    refine ⟨a i + ∑ j ∈ I, a (i.succAbove j), ?_, ?_⟩
    · rw [mem_subseqSums_iff]
      have hnotmem : i ∉ I.image i.succAbove := by
        simp only [mem_image, not_exists, not_and]
        intro j _
        exact i.succAbove_ne j
      refine ⟨insert i (I.image i.succAbove), Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
    · simp only [vadd_eq_add]; abel
  exact mem_inter.mpr ⟨h2, h1⟩

/-- Translation boundary identity |(x +ᵥ A) \ A| = |A| - |(x +ᵥ A) ∩ A| -/
lemma card_vadd_sdiff_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) :
    ((x +ᵥ A) \ A).card = A.card - ((x +ᵥ A) ∩ A).card := by
  have h := Finset.card_sdiff_add_card_inter (x +ᵥ A) A
  rw [Finset.card_vadd_finset] at h
  omega

lemma card_vadd_sdiff_neg_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) :
    ((x +ᵥ A) \ A).card = (((-x) +ᵥ A) \ A).card := by
  rw [card_vadd_sdiff_eq, card_vadd_sdiff_eq]
  congr 1
  have h : ((-x) +ᵥ ((x +ᵥ A) ∩ A)) = A ∩ ((-x) +ᵥ A) := by
    ext y
    simp only [Finset.mem_vadd_finset, mem_inter]
    constructor
    · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hz⟩, rfl⟩
      refine ⟨?_, ⟨x +ᵥ w, hz, rfl⟩⟩
      simpa [vadd_eq_add] using hw
    · rintro ⟨hy, ⟨w, hw, rfl⟩⟩
      refine ⟨w, ⟨⟨(-x) + w, ?_, ?_⟩, hw⟩, rfl⟩
      · simpa [vadd_eq_add] using hy
      · simp [vadd_eq_add]
  rw [← Finset.card_vadd_finset (-x) ((x +ᵥ A) ∩ A), h, Finset.inter_comm]

lemma card_vadd_sdiff_le_sub_succAbove {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin (k + 1) → G) (i : Fin (k + 1)) :
    ((a i +ᵥ subseqSums a) \ subseqSums a).card ≤
      (subseqSums a).card - (subseqSums (a ∘ i.succAbove)).card := by
  rw [card_vadd_sdiff_neg_eq, card_vadd_sdiff_eq]
  exact Nat.sub_le_sub_left (Finset.card_le_card (subseqSums_succAbove_subset_inter a i)) _

/-! ### Section 2: Rank <= 2 finite abelian groups and Structure Theorem -/

/-- A finite abelian group has rank at most 2 if for every prime p, its p-torsion has size <= p^2 -/
def HasRankLeTwo (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ p : ℕ, p.Prime → Nat.card {x : G // p • x = 0} ≤ p ^ 2

noncomputable def coExp (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  Fintype.card G / AddMonoid.exponent G

lemma hasRankLeTwo_of_addEquiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) (hG : HasRankLeTwo G) : HasRankLeTwo H := by
  intro p hp
  let e' : {x : G // p • x = 0} ≃ {y : H // p • y = 0} :=
    { toFun := fun x => ⟨e x.1, by rw [← map_nsmul, x.2, map_zero]⟩
      invFun := fun y => ⟨e.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  rw [← Nat.card_congr e']
  exact hG p hp

lemma hasRankLeTwo_subgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (H : AddSubgroup G) [Fintype H] : HasRankLeTwo H := by
  intro p hp
  let f : {x : H // p • x = 0} → {x : G // p • x = 0} :=
    fun x => ⟨x.1.1, by
      have := congrArg Subtype.val x.2
      simpa using this⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hv : x.1.1 = y.1.1 := congrArg (Subtype.val : {x : G // p • x = 0} → G) hxy
    exact Subtype.ext (Subtype.ext hv)
  exact (Nat.card_le_card_of_injective f hf).trans (hG p hp)

/-- For any finite abelian group G and natural number m, |G[m]| = |G / mG| -/
lemma card_torsion_eq_card_quot_nsmul {G : Type*} [AddCommGroup G] [Fintype G] (m : ℕ) :
    Nat.card {x : G // m • x = 0} =
      Nat.card (G ⧸ (nsmulAddMonoidHom m : G →+ G).range) := by
  let φ : G →+ G := nsmulAddMonoidHom m
  have h1 : Nat.card G = Nat.card φ.range * Nat.card φ.ker := by
    have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
    have he : (G ⧸ φ.ker) ≃+ φ.range := QuotientAddGroup.quotientKerEquivRange φ
    rw [Nat.card_congr he.toEquiv] at hq
    exact hq
  have h2 : Nat.card G = Nat.card (G ⧸ φ.range) * Nat.card φ.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  have hker : Nat.card φ.ker = Nat.card (G ⧸ φ.range) := by
    rw [mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans h2)
  have hker2 : Nat.card {x : G // m • x = 0} = Nat.card φ.ker := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact hker2.trans hker

lemma hasRankLeTwo_quotient {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (K : AddSubgroup G) [Fintype (G ⧸ K)] :
    HasRankLeTwo (G ⧸ K) := by
  intro p hp
  rw [card_torsion_eq_card_quot_nsmul]
  let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
  let qK : (G ⧸ K) →+ (G ⧸ K) ⧸ (nsmulAddMonoidHom p : (G ⧸ K) →+ (G ⧸ K)).range :=
    QuotientAddGroup.mk' _
  let comp : G →+ (G ⧸ K) ⧸ (nsmulAddMonoidHom p : (G ⧸ K) →+ (G ⧸ K)).range := qK.comp π
  have hsurj : Function.Surjective comp :=
    (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective K)
  have hle : (nsmulAddMonoidHom p : G →+ G).range ≤ comp.ker := by
    rintro _ ⟨x, rfl⟩
    change qK (π (p • x)) = 0
    rw [map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨π x, rfl⟩
  let f : G ⧸ (nsmulAddMonoidHom p : G →+ G).range →+
      (G ⧸ K) ⧸ (nsmulAddMonoidHom p : (G ⧸ K) →+ (G ⧸ K)).range :=
    QuotientAddGroup.lift _ comp hle
  have hf_surj : Function.Surjective f := by
    intro y
    rcases hsurj y with ⟨x, rfl⟩
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hle_card : Nat.card ((G ⧸ K) ⧸ (nsmulAddMonoidHom p : (G ⧸ K) →+ (G ⧸ K)).range) ≤
      Nat.card (G ⧸ (nsmulAddMonoidHom p : G →+ G).range) :=
    Nat.card_le_card_of_surjective f hf_surj
  rw [← card_torsion_eq_card_quot_nsmul (G := G)] at hle_card
  exact hle_card.trans (hG p hp)

lemma card_torsion_zmod (n p : ℕ) [NeZero n] (hp : p.Prime) :
    Nat.card {x : ZMod n // p • x = 0} ≤ p := by
  classical
  have hle : Fintype.card {x : ZMod n // p • x = 0} ≤ Nat.gcd p n := by
    let S := Finset.univ.filter (fun x : ZMod n => p • x = 0)
    have hcard : Fintype.card {x : ZMod n // p • x = 0} = S.card := Fintype.card_subtype _
    rw [hcard]
    let d := Nat.gcd p n
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n hp.pos
    have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right p n
    have hsub : S ⊆ (Finset.range d).image (fun k => ((k * (n / d) : ℕ) : ZMod n)) := by
      intro x hx
      simp only [S, mem_filter, mem_univ, true_and] at hx
      set m := x.val with hm_def
      have hm_lt : m < n := ZMod.val_lt x
      have h1 : n ∣ p * m := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [Nat.cast_mul, hm_def, ZMod.natCast_zmod_val] using hx
      have h2 : (n / d) ∣ (p / d) * m := by
        have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
        have hmul_p : d * (p / d) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p n)
        have h1' : d * (n / d) ∣ d * ((p / d) * m) := by
          rw [hmul_eq, ← mul_assoc, hmul_p]
          exact h1
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h1'
      have hcop : Nat.Coprime (n / d) (p / d) :=
        (Nat.coprime_div_gcd_div_gcd hd_pos).symm
      have hdvd : (n / d) ∣ m := hcop.dvd_of_dvd_mul_left h2
      rcases hdvd with ⟨k, hk⟩
      have hlt : k < d := by
        have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd_dvd_n) hd_pos
        have hmul_eq : (n / d) * d = n := Nat.div_mul_cancel hd_dvd_n
        have hlt' : (n / d) * k < (n / d) * d := by rw [← hk, hmul_eq]; exact hm_lt
        exact Nat.lt_of_mul_lt_mul_left hlt'
      rw [mem_image]
      refine ⟨k, mem_range.mpr hlt, ?_⟩
      rw [mul_comm, ← hk, hm_def, ZMod.natCast_zmod_val]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [d]))
  rw [Nat.card_eq_fintype_card]
  exact hle.trans (Nat.gcd_le_left n hp.pos)

lemma hasRankLeTwo_zmod_prod (n : ℕ) [NeZero n] : HasRankLeTwo (ZMod n × ZMod n) := by
  intro p hp
  let e : {x : ZMod n × ZMod n // p • x = 0} ≃
      {x : ZMod n // p • x = 0} × {y : ZMod n // p • y = 0} :=
    { toFun := fun x => (⟨x.1.1, by simpa using congrArg Prod.fst x.2⟩,
                         ⟨x.1.2, by simpa using congrArg Prod.snd x.2⟩)
      invFun := fun xy => ⟨(xy.1.1, xy.2.1), by ext <;> [exact xy.1.2; exact xy.2.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, sq]
  exact Nat.mul_le_mul (card_torsion_zmod n p hp) (card_torsion_zmod n p hp)

/-- p-torsion of ZMod (p ^ k) has card >= p when k >= 1 -/
lemma prime_le_card_torsion_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ≤ Nat.card {x : ZMod (p ^ k) // p • x = 0} := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let f : Fin p → {x : ZMod (p ^ k) // p • x = 0} := fun j =>
    ⟨((j.1 * p ^ (k - 1) : ℕ) : ZMod (p ^ k)), by
      rw [nsmul_eq_mul, ← Nat.cast_mul]
      have hdvd : p ^ k ∣ p * (j.1 * p ^ (k - 1)) := by
        refine ⟨j.1, ?_⟩
        calc p * (j.1 * p ^ (k - 1)) = (p * p ^ (k - 1)) * j.1 := by ring
          _ = p ^ k * j.1 := by rw [← pow_succ', Nat.sub_add_cancel hk]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd⟩
  have hf : Function.Injective f := by
    intro j₁ j₂ h
    have hval := congrArg (fun z => z.1.val) h
    have hlt : ∀ j : Fin p, j.1 * p ^ (k - 1) < p ^ k := by
      intro j
      calc j.1 * p ^ (k - 1) < p * p ^ (k - 1) :=
            Nat.mul_lt_mul_of_pos_right j.2 (pow_pos hp.pos _)
        _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt j₁), Nat.mod_eq_of_lt (hlt j₂)] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hval)
  simpa using Nat.card_le_card_of_injective f hf

/-- Combining two coprime pairs ZMod d1 x ZMod e1 and ZMod d2 x ZMod e2 -/
def zmodProdCombine {d₁ e₁ d₂ e₂ : ℕ} (hd : d₁.Coprime d₂) (he : e₁.Coprime e₂) :
    (ZMod d₁ × ZMod e₁) × (ZMod d₂ × ZMod e₂) ≃+ ZMod (d₁ * d₂) × ZMod (e₁ * e₂) :=
  ((AddEquiv.prodProdProdComm (ZMod d₁) (ZMod e₁) (ZMod d₂) (ZMod e₂)).trans
    ((ZMod.chineseRemainder hd).toAddEquiv.symm.prodCongr
      (ZMod.chineseRemainder he).toAddEquiv.symm))

/-- Structure theorem: any finite abelian group of rank <= 2 is isomorphic to ZMod d x ZMod e with d | e -/
theorem rankLeTwo_structure (G : Type*) [AddCommGroup G] [Fintype G] (hG : HasRankLeTwo G) :
    ∃ d e : ℕ, 1 ≤ d ∧ 1 ≤ e ∧ d ∣ e ∧ Nonempty (G ≃+ ZMod d × ZMod e) := by
  classical
  obtain ⟨ι, hι, p, hp, k, ⟨eG⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let ι' := {i : ι // 1 ≤ k i}
  have : ∀ i : ι', NeZero (p i.1 ^ k i.1) := fun i => ⟨pow_ne_zero _ (hp i.1).ne_zero⟩
  have h1 : ∀ i : ι, ¬ (1 ≤ k i) → Subsingleton (ZMod (p i ^ k i)) := by
    intro i hi
    have hk0 : k i = 0 := by omega
    rw [hk0, pow_zero]
    infer_instance
  let e1 : (⨁ i : ι, ZMod (p i ^ k i)) ≃+ ((i : ι') → ZMod (p i.1 ^ k i.1)) :=
    { toFun := fun x i => x i.1
      invFun := fun y =>
        (DirectSum.addEquivProd _).symm (fun i => if h : 1 ≤ k i then y ⟨i, h⟩ else 0)
      left_inv := fun x => by
        apply DirectSum.ext
        intro i
        have happly : ∀ f : (i : ι) → ZMod (p i ^ k i),
            ((DirectSum.addEquivProd _).symm f) i = f i := fun f =>
          congrFun ((DirectSum.addEquivProd _).apply_symm_apply f) i
        rw [happly]
        split_ifs with h
        · rfl
        · exact @Subsingleton.elim _ (h1 i h) _ _
      right_inv := fun y => by
        funext ⟨i, hi⟩
        have happly : ∀ f : (i : ι) → ZMod (p i ^ k i),
            ((DirectSum.addEquivProd (fun i : ι => ZMod (p i ^ k i))).symm f) i = f i := fun f =>
          congrFun ((DirectSum.addEquivProd (fun i : ι => ZMod (p i ^ k i))).apply_symm_apply f) i
        change ((DirectSum.addEquivProd (fun i : ι => ZMod (p i ^ k i))).symm
          (fun j => if h : 1 ≤ k j then y ⟨j, h⟩ else 0)) i = y ⟨i, hi⟩
        rw [happly]
        simp [hi]
      map_add' := fun x y => by
        funext ⟨i, hi⟩
        simp }
  let eTot : G ≃+ ((i : ι') → ZMod (p i.1 ^ k i.1)) := eG.trans e1
  have hR : HasRankLeTwo ((i : ι') → ZMod (p i.1 ^ k i.1)) := hasRankLeTwo_of_addEquiv eTot hG
  have hle2 : ∀ q : ℕ, q.Prime → (Finset.univ.filter fun i : ι' => p i.1 = q).card ≤ 2 := by
    intro q hq
    let S := Finset.univ.filter fun i : ι' => p i.1 = q
    change S.card ≤ 2
    have hpow : q ^ S.card ≤ Nat.card {x : (i : ι') → ZMod (p i.1 ^ k i.1) // q • x = 0} := by
      let emb : ((i : S) → {z : ZMod (p i.1.1 ^ k i.1.1) // q • z = 0}) →
          {x : (i : ι') → ZMod (p i.1 ^ k i.1) // q • x = 0} := fun f =>
        ⟨fun i => if h : i ∈ S then (f ⟨i, h⟩).1 else 0, by
          funext i
          simp only [Pi.smul_apply, Pi.zero_apply]
          split_ifs with h
          · exact (f ⟨i, h⟩).2
          · simp⟩
      have hemb : Function.Injective emb := by
        intro f₁ f₂ heq
        funext ⟨i, hi⟩
        have := congrFun (congrArg Subtype.val heq) i
        simp only [emb, hi, dite_true] at this
        exact Subtype.ext this
      have hcard := Nat.card_le_card_of_injective emb hemb
      rw [Nat.card_pi] at hcard
      calc q ^ S.card = ∏ _i : S, q := by simp
        _ ≤ ∏ i : S, Nat.card {z : ZMod (p i.1.1 ^ k i.1.1) // q • z = 0} := by
            apply Finset.prod_le_prod'
            intro i _
            have hpi : p i.1.1 = q := (mem_filter.mp i.2).2
            rw [hpi]
            exact prime_le_card_torsion_zmod_pow hq i.1.2
        _ ≤ _ := hcard
    have hle_sq : q ^ S.card ≤ q ^ 2 := hpow.trans (hR q hq)
    by_contra hgt
    have h3 : 3 ≤ S.card := by omega
    have hq3 : q ^ 3 ≤ q ^ S.card := Nat.pow_le_pow_right hq.pos h3
    have hlt : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right hq.one_lt (by omega)
    omega
  let P : Finset ℕ := Finset.univ.image fun i : ι' => p i.1
  have hP_prime : ∀ q ∈ P, q.Prime := by
    intro q hq
    rcases mem_image.mp hq with ⟨i, _, rfl⟩
    exact hp i.1
  suffices hQ : ∀ Q : Finset ℕ, Q ⊆ P →
      ∃ d e : ℕ, 1 ≤ d ∧ 1 ≤ e ∧ d ∣ e ∧ (∀ r : ℕ, r.Prime → r ∣ e → r ∈ Q) ∧
        Nonempty (((i : {i : ι' // p i.1 ∈ Q}) → ZMod (p i.1.1 ^ k i.1.1)) ≃+ ZMod d × ZMod e) by
    obtain ⟨d, e, hd, he, hde, _, ⟨eQ⟩⟩ := hQ P Subset.rfl
    let eAll : ((i : ι') → ZMod (p i.1 ^ k i.1)) ≃+
        ((i : {i : ι' // p i.1 ∈ P}) → ZMod (p i.1.1 ^ k i.1.1)) :=
      { toFun := fun f i => f i.1
        invFun := fun g i => g ⟨i, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    exact ⟨d, e, hd, he, hde, ⟨(eTot.trans eAll).trans eQ⟩⟩
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, 1, le_rfl, le_rfl, dvd_refl 1, ?_, ⟨?_⟩⟩
    · intro r hr h1
      exact absurd (Nat.le_of_dvd zero_lt_one h1) (not_le.mpr hr.one_lt)
    · exact
        { toFun := fun _ => (0, 0)
          invFun := fun _ i => False.elim (Finset.notMem_empty _ i.2)
          left_inv := fun _ => by funext i; exact False.elim (Finset.notMem_empty _ i.2)
          right_inv := fun ⟨_, _⟩ => by ext <;> exact Subsingleton.elim _ _
          map_add' := fun _ _ => by simp }
  | insert q Q hqQ ih =>
    intro hsub
    have hqP : q ∈ P := hsub (mem_insert_self q Q)
    have hq_prime : q.Prime := hP_prime q hqP
    have hQsub : Q ⊆ P := (Finset.subset_insert q Q).trans hsub
    obtain ⟨d₁, e₁, hd₁, he₁, hde₁, hfac₁, ⟨eQ⟩⟩ := ih hQsub
    let Sq := Finset.univ.filter fun i : ι' => p i.1 = q
    have hSq_le : Sq.card ≤ 2 := hle2 q hq_prime
    have hq_fiber : ∃ a b : ℕ, a ≤ b ∧
        Nonempty (((i : {i : ι' // p i.1 = q}) → ZMod (p i.1.1 ^ k i.1.1)) ≃+
          ZMod (q ^ a) × ZMod (q ^ b)) := by
      have hcard_eq : Fintype.card {i : ι' // p i.1 = q} = Sq.card := Fintype.card_subtype _
      rcases Nat.le_succ_iff.mp (hcard_eq ▸ hSq_le) with hle1 | hcard2
      · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
        · have h0 : Fintype.card {i : ι' // p i.1 = q} = 0 := Nat.le_zero.mp hcard0
          have : IsEmpty {i : ι' // p i.1 = q} := Fintype.card_eq_zero_iff.mp h0
          refine ⟨0, 0, le_rfl, ⟨?_⟩⟩
          have hsub0 : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
          exact
            { toFun := fun _ => (0, 0)
              invFun := fun _ i => isEmptyElim i
              left_inv := fun _ => by funext i; exact isEmptyElim i
              right_inv := fun ⟨_, _⟩ => by ext <;> exact @Subsingleton.elim _ hsub0 _ _
              map_add' := fun _ _ => by ext <;> exact @Subsingleton.elim _ hsub0 _ _ }
        · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard1
          refine ⟨0, k i₀.1.1, Nat.zero_le _, ⟨?_⟩⟩
          have hsub0 : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
          have heq : p i₀.1.1 ^ k i₀.1.1 = q ^ k i₀.1.1 := by rw [i₀.2]
          exact
            { toFun := fun f => (0, (ZMod.ringEquivCongr heq).toAddEquiv (f i₀))
              invFun := fun z i =>
                (hi₀ i).symm ▸ (ZMod.ringEquivCongr heq).toAddEquiv.symm z.2
              left_inv := fun f => by
                funext i
                have hi := hi₀ i
                subst hi
                simp
              right_inv := fun ⟨_, _⟩ => by
                ext
                · exact @Subsingleton.elim _ hsub0 _ _
                · simp
              map_add' := fun f g => by
                ext
                · exact @Subsingleton.elim _ hsub0 _ _
                · exact map_add (ZMod.ringEquivCongr heq).toAddEquiv (f i₀) (g i₀) }
      · have hcard2' : (Finset.univ : Finset {i : ι' // p i.1 = q}).card = 2 := by
          simpa using hcard2
        obtain ⟨i₁, i₂, hne, huniv⟩ := Finset.card_eq_two.mp hcard2'
        have hall : ∀ w : {i : ι' // p i.1 = q}, w = i₁ ∨ w = i₂ := by
          intro w
          have hw : w ∈ ({i₁, i₂} : Finset _) := huniv ▸ mem_univ w
          simpa using hw
        have hswap : ∃ u v : {i : ι' // p i.1 = q}, u ≠ v ∧ (∀ w, w = u ∨ w = v) ∧
            k u.1.1 ≤ k v.1.1 := by
          rcases le_total (k i₁.1.1) (k i₂.1.1) with hle | hle
          · exact ⟨i₁, i₂, hne, hall, hle⟩
          · exact ⟨i₂, i₁, hne.symm, fun w => (hall w).symm, hle⟩
        rcases hswap with ⟨u, v, huv, huv_all, huv_le⟩
        refine ⟨k u.1.1, k v.1.1, huv_le, ⟨?_⟩⟩
        have hu : p u.1.1 ^ k u.1.1 = q ^ k u.1.1 := by rw [u.2]
        have hv : p v.1.1 ^ k v.1.1 = q ^ k v.1.1 := by rw [v.2]
        exact
          { toFun := fun f =>
              ((ZMod.ringEquivCongr hu).toAddEquiv (f u),
               (ZMod.ringEquivCongr hv).toAddEquiv (f v))
            invFun := fun z w =>
              if h : w = u then h ▸ (ZMod.ringEquivCongr hu).toAddEquiv.symm z.1
              else
                have h2 : w = v := (huv_all w).resolve_left h
                h2 ▸ (ZMod.ringEquivCongr hv).toAddEquiv.symm z.2
            left_inv := fun f => by
              funext w
              rcases huv_all w with rfl | rfl
              · simp
              · simp [huv.symm]
            right_inv := fun ⟨_, _⟩ => by
              ext
              · simp
              · simp [huv.symm]
            map_add' := fun f g => by
              ext <;> simp [map_add] }
    obtain ⟨a, b, hab, ⟨eq_fib⟩⟩ := hq_fiber
    have hcop_q_e1 : Nat.Coprime e₁ q := by
      rw [Nat.coprime_comm]
      exact hq_prime.coprime_iff_not_dvd.mpr fun h => hqQ (hfac₁ q hq_prime h)
    have hcop_e : Nat.Coprime e₁ (q ^ b) := hcop_q_e1.pow_right b
    have hcop_d : Nat.Coprime d₁ (q ^ a) :=
      (hcop_q_e1.coprime_dvd_left hde₁).pow_right a
    let eSplit : ((i : {i : ι' // p i.1 ∈ insert q Q}) → ZMod (p i.1.1 ^ k i.1.1)) ≃+
        ((i : {i : ι' // p i.1 ∈ Q}) → ZMod (p i.1.1 ^ k i.1.1)) ×
        ((i : {i : ι' // p i.1 = q}) → ZMod (p i.1.1 ^ k i.1.1)) :=
      { toFun := fun f =>
          (fun i => f ⟨i.1, mem_insert_of_mem i.2⟩,
           fun i => f ⟨i.1, mem_insert.mpr (Or.inl i.2)⟩)
        invFun := fun fg i =>
          if h : p i.1.1 = q then fg.2 ⟨i.1, h⟩
          else fg.1 ⟨i.1, (mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f => by
          funext ⟨i, hi⟩
          dsimp
          split_ifs with h <;> rfl
        right_inv := fun ⟨f, g⟩ => by
          ext i
          · dsimp
            have hne : p i.1.1 ≠ q := fun he => hqQ (he ▸ i.2)
            simp [hne]
          · dsimp
            simp [i.2]
        map_add' := fun _ _ => rfl }
    refine ⟨d₁ * q ^ a, e₁ * q ^ b, Nat.mul_pos hd₁ (pow_pos hq_prime.pos _),
      Nat.mul_pos he₁ (pow_pos hq_prime.pos _),
      mul_dvd_mul hde₁ (Nat.pow_dvd_pow q hab), ?_, ⟨?_⟩⟩
    · intro r hr hrdvd
      rcases hr.dvd_mul.mp hrdvd with h1 | h2
      · exact mem_insert_of_mem (hfac₁ r hr h1)
      · have hrq : r ∣ q := hr.dvd_of_dvd_pow h2
        have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq_prime).mp hrq
        exact mem_insert.mpr (Or.inl hreq)
    · exact (eSplit.trans (eQ.prodCongr eq_fib)).trans (zmodProdCombine hcop_d hcop_e)

lemma addEquiv_exponent_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    AddMonoid.exponent G = AddMonoid.exponent H := by
  apply Nat.dvd_antisymm
  · exact AddMonoidHom.exponent_dvd (f := e.symm.toAddMonoidHom) e.symm.surjective
  · exact AddMonoidHom.exponent_dvd (f := e.toAddMonoidHom) e.surjective

/-- Properties of G ≃+ ZMod d × ZMod e with 1 ≤ d, 1 ≤ e, d ∣ e -/
lemma card_and_exponent_of_zmod_prod {G : Type*} [AddCommGroup G] [Fintype G]
    {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hde : d ∣ e) (eqv : G ≃+ ZMod d × ZMod e) :
    Fintype.card G = d * e ∧ AddMonoid.exponent G = e ∧ coExp G = d := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero e := ⟨by omega⟩
  have hcard : Fintype.card G = d * e := by
    rw [Fintype.card_congr eqv.toEquiv, Fintype.card_prod, ZMod.card, ZMod.card]
  have hexp_zmod : ∀ m : ℕ, [NeZero m] → AddMonoid.exponent (ZMod m) = m := by
    intro m _
    have h1 : AddMonoid.exponent (ZMod m) ∣ m :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have h2 : m ∣ AddMonoid.exponent (ZMod m) := by
      have hord := AddMonoid.addOrder_dvd_exponent (1 : ZMod m)
      rwa [ZMod.addOrderOf_one m] at hord
    exact Nat.dvd_antisymm h1 h2
  have hexp : AddMonoid.exponent G = e := by
    rw [addEquiv_exponent_eq eqv, AddMonoid.exponent_prod, hexp_zmod d, hexp_zmod e]
    exact Nat.lcm_eq_right hde
  have hco : coExp G = d := by
    rw [coExp, hcard, hexp, Nat.mul_div_cancel d (by omega : 0 < e)]
  exact ⟨hcard, hexp, hco⟩

lemma rankLeTwo_params {G : Type*} [AddCommGroup G] [Fintype G] (hG : HasRankLeTwo G) :
    1 ≤ coExp G ∧ 1 ≤ AddMonoid.exponent G ∧ coExp G ∣ AddMonoid.exponent G ∧
      Fintype.card G = coExp G * AddMonoid.exponent G ∧
      Nonempty (G ≃+ ZMod (coExp G) × ZMod (AddMonoid.exponent G)) := by
  obtain ⟨d, e, hd, he, hde, ⟨eqv⟩⟩ := rankLeTwo_structure G hG
  obtain ⟨hcard, hexp, hco⟩ := card_and_exponent_of_zmod_prod hd he hde eqv
  rw [hco, hexp]
  exact ⟨hd, he, hde, hcard, ⟨eqv⟩⟩

/-- For any cyclic subgroup K of G, |K| ≤ exp(G) and coExp(G) ≤ |G / K| -/
lemma card_cyclic_le_exponent {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (K : AddSubgroup G) [Fintype K] (hK : IsAddCyclic K) :
    Fintype.card K ≤ AddMonoid.exponent G := by
  obtain ⟨_, he, _, _, _⟩ := rankLeTwo_params hG
  obtain ⟨⟨g, hg⟩, hgen⟩ := hK
  have hdvd : addOrderOf g ∣ AddMonoid.exponent G := AddMonoid.addOrder_dvd_exponent g
  have hcard : Fintype.card K = addOrderOf g := by
    have hK_eq : K = AddSubgroup.zmultiples g := by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := hgen ⟨x, hx⟩
        exact ⟨n, congrArg Subtype.val hn⟩
      · rintro ⟨n, rfl⟩
        exact K.zsmul_mem hg n
    have he1 : Fintype.card K = Nat.card K := (Nat.card_eq_fintype_card).symm
    rw [he1, hK_eq, Nat.card_zmultiples]
  rw [hcard]
  exact Nat.le_of_dvd (by omega) hdvd

lemma coExp_le_card_quotient_of_cyclic {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (K : AddSubgroup G) [Fintype K] [Fintype (G ⧸ K)]
    (hK : IsAddCyclic K) :
    coExp G ≤ Fintype.card (G ⧸ K) := by
  obtain ⟨_, _, _, hcard, _⟩ := rankLeTwo_params hG
  have hK_le : Fintype.card K ≤ AddMonoid.exponent G := card_cyclic_le_exponent hG K hK
  have hlag : Fintype.card G = Fintype.card (G ⧸ K) * Fintype.card K := by
    simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  have hK_pos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  have h1 : coExp G * Fintype.card K ≤ Fintype.card (G ⧸ K) * Fintype.card K := by
    calc coExp G * Fintype.card K ≤ coExp G * AddMonoid.exponent G :=
          Nat.mul_le_mul_left _ hK_le
      _ = Fintype.card G := hcard.symm
      _ = Fintype.card (G ⧸ K) * Fintype.card K := hlag
  exact Nat.le_of_mul_le_mul_right h1 hK_pos

/-- Quotient by an element of order 2 when coExp G >= 3 is still non-cyclic (coExp >= 2) -/
lemma coExp_quot_order_two_ge_two {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (hco : 3 ≤ coExp G) (g : G) (hg : addOrderOf g = 2)
    [Fintype (G ⧸ AddSubgroup.zmultiples g)] :
    2 ≤ coExp (G ⧸ AddSubgroup.zmultiples g) := by
  let K := AddSubgroup.zmultiples g
  have hGq : HasRankLeTwo (G ⧸ K) := hasRankLeTwo_quotient hG K
  obtain ⟨_, he, _, hcardG, _⟩ := rankLeTwo_params hG
  obtain ⟨hdq, _, _, hcardQ, _⟩ := rankLeTwo_params hGq
  have hK_card : Nat.card K = 2 := by rw [Nat.card_zmultiples, hg]
  have hlag : Fintype.card G = Fintype.card (G ⧸ K) * 2 := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
    rw [hK_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact h
  have hexp_le : AddMonoid.exponent (G ⧸ K) ≤ AddMonoid.exponent G := by
    have hdvd : AddMonoid.exponent (G ⧸ K) ∣ AddMonoid.exponent G :=
      AddMonoidHom.exponent_dvd (QuotientAddGroup.mk'_surjective K)
    exact Nat.le_of_dvd (by omega) hdvd
  change 2 ≤ coExp (G ⧸ K)
  by_contra hlt
  have hq1 : coExp (G ⧸ K) = 1 := by omega
  rw [hq1, one_mul] at hcardQ
  have h1 : 3 * AddMonoid.exponent G ≤ Fintype.card G := by
    rw [hcardG]; exact Nat.mul_le_mul_right _ hco
  have h2 : Fintype.card G ≤ 2 * AddMonoid.exponent G := by
    rw [hlag, hcardQ, mul_comm]; exact Nat.mul_le_mul_left 2 hexp_le
  omega

/-! ### Section 3: Davenport constant D(ZMod d x ZMod e) <= d + e - 1 -/

section Davenport

private noncomputable def cwPoly {p : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ZMod p) :
    MvPolynomial s (ZMod p) :=
  ∑ i : s, MvPolynomial.C (c i.1) * MvPolynomial.X i ^ (p - 1)

private lemma totalDegree_cwPoly {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (c : ι → ZMod p) : (cwPoly s c).totalDegree ≤ p - 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  calc (MvPolynomial.C (c i.1) * MvPolynomial.X i ^ (p - 1)).totalDegree
      ≤ (MvPolynomial.C (c i.1)).totalDegree + (MvPolynomial.X i ^ (p - 1)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (p - 1) := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_X_pow _ _).le 0
    _ = p - 1 := zero_add _

private lemma eval_cwPoly_zero {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (c : ι → ZMod p) : MvPolynomial.eval 0 (cwPoly s c) = 0 := by
  simp [cwPoly, map_sum, map_pow, hp.one_lt, tsub_eq_zero_iff_le]

private lemma eval_cwPoly {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ZMod p) (x : s → ZMod p) :
    MvPolynomial.eval x (cwPoly s c) = ∑ i ∈ Finset.univ.filter (fun i : s => x i ≠ 0), c i.1 := by
  classical
  have : NeZero p := inferInstance
  simp only [cwPoly, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    ZMod.pow_card_sub_one, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Chevalley-Warning: D(ZMod p x ZMod p) <= 2p - 1 for prime p -/
lemma davenport_zmod_prime_sq {p : ℕ} (hp : p.Prime) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (a : ι → ZMod p × ZMod p) (hs : s.card = 2 * p - 1) :
    ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let g₁ := cwPoly s (fun i => (a i).1)
  let g₂ := cwPoly s (fun i => (a i).2)
  set N := Fintype.card {x : s → ZMod p // MvPolynomial.eval x g₁ = 0 ∧ MvPolynomial.eval x g₂ = 0}
  let zero_sol : {x : s → ZMod p // MvPolynomial.eval x g₁ = 0 ∧ MvPolynomial.eval x g₂ = 0} :=
    ⟨0, eval_cwPoly_zero hp s _, eval_cwPoly_zero hp s _⟩
  have hN₀ : 0 < N := @Fintype.card_pos _ _ ⟨zero_sol⟩
  have hdeg : g₁.totalDegree + g₂.totalDegree < Fintype.card s := by
    have hcard : Fintype.card s = 2 * p - 1 := by simp [hs]
    have h1 : g₁.totalDegree ≤ p - 1 := totalDegree_cwPoly s (fun i => (a i).1)
    have h2 : g₂.totalDegree ≤ p - 1 := totalDegree_cwPoly s (fun i => (a i).2)
    have hp2 := hp.two_le
    omega
  have hpN : p ∣ N := char_dvd_card_solutions_of_add_lt p hdeg
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    (hp.one_lt.trans_le (Nat.le_of_dvd hN₀ hpN)) zero_sol
  let F := Finset.univ.filter fun i : s => x.1 i ≠ 0
  let t : Finset ι := F.image Subtype.val
  refine ⟨t, ?_, ?_, ?_⟩
  · intro y hy; rcases mem_image.mp hy with ⟨i, _, rfl⟩; exact i.2
  · have hne : ∃ i : s, x.1 i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (Subtype.ext (funext hall))
    rcases hne with ⟨i, hi⟩
    exact ⟨i.1, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩
  · have h0 := x.2.1
    have h1 := x.2.2
    rw [eval_cwPoly] at h0 h1
    ext
    · simp only [Prod.fst_sum, Prod.fst_zero, t]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact h0
    · simp only [Prod.snd_sum, Prod.snd_zero, t]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact h1

private noncomputable def etaFin3 {p : ℕ} {ι : Type*} (s₀ : Finset ι)
    (a : ι → ZMod p × ZMod p) (j : Fin 3) : MvPolynomial s₀ (ZMod p) :=
  match j with
  | ⟨0, _⟩ => cwPoly s₀ (fun i => (a i).1)
  | ⟨1, _⟩ => cwPoly s₀ (fun i => (a i).2)
  | ⟨2, _⟩ => cwPoly s₀ (fun _ => 1)

/-- Chevalley-Warning + splitting: eta(ZMod p x ZMod p) <= 3p - 2 for prime p -/
lemma eta_zmod_prime_sq {p : ℕ} (hp : p.Prime) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (a : ι → ZMod p × ZMod p) (hs : 3 * p - 2 ≤ s.card) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s₀, hs₀s, hs₀card⟩ := Finset.exists_subset_card_eq hs
  let f := etaFin3 s₀ a
  have hsum_deg : ∑ j ∈ (Finset.univ : Finset (Fin 3)), (f j).totalDegree < Fintype.card s₀ := by
    have hcard : Fintype.card s₀ = 3 * p - 2 := by simp [hs₀card]
    rw [hcard, Fin.sum_univ_three]
    have h0 : (f 0).totalDegree ≤ p - 1 := totalDegree_cwPoly s₀ (fun i => (a i).1)
    have h1 : (f 1).totalDegree ≤ p - 1 := totalDegree_cwPoly s₀ (fun i => (a i).2)
    have h2 : (f 2).totalDegree ≤ p - 1 := totalDegree_cwPoly s₀ (fun _ => 1)
    have hp2 := hp.two_le
    omega
  have hpN_raw := char_dvd_card_solutions_of_sum_lt (s := Finset.univ) (f := f) p hsum_deg
  let zero_sol : {x : s₀ → ZMod p // ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      MvPolynomial.eval x (f j) = 0} :=
    ⟨0, fun j _ => by
      fin_cases j
      · exact eval_cwPoly_zero hp s₀ (fun i => (a i).1)
      · exact eval_cwPoly_zero hp s₀ (fun i => (a i).2)
      · exact eval_cwPoly_zero hp s₀ (fun _ => 1)⟩
  have hN₀ : 0 < Fintype.card {x : s₀ → ZMod p // ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      MvPolynomial.eval x (f j) = 0} := @Fintype.card_pos _ _ ⟨zero_sol⟩
  have hpN : p ∣ Fintype.card {x : s₀ → ZMod p // ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      MvPolynomial.eval x (f j) = 0} := by
    convert hpN_raw
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    (hp.one_lt.trans_le (Nat.le_of_dvd hN₀ hpN)) zero_sol
  let F := Finset.univ.filter fun i : s₀ => x.1 i ≠ 0
  let t : Finset ι := F.image Subtype.val
  have ht_sub : t ⊆ s₀ := by
    intro y hy; rcases mem_image.mp hy with ⟨i, _, rfl⟩; exact i.2
  have ht_ne : t.Nonempty := by
    have hne : ∃ i : s₀, x.1 i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (Subtype.ext (funext hall))
    rcases hne with ⟨i, hi⟩
    exact ⟨i.1, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩
  have ht_card : t.card = F.card := Finset.card_image_of_injective F Subtype.val_injective
  have ht_sum : ∑ i ∈ t, a i = 0 := by
    have h0 : MvPolynomial.eval x.1 (cwPoly s₀ (fun i => (a i).1)) = 0 := x.2 0 (mem_univ _)
    have h1 : MvPolynomial.eval x.1 (cwPoly s₀ (fun i => (a i).2)) = 0 := x.2 1 (mem_univ _)
    rw [eval_cwPoly] at h0 h1
    ext
    · simp only [Prod.fst_sum, Prod.fst_zero, t]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact h0
    · simp only [Prod.snd_sum, Prod.snd_zero, t]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact h1
  have hp_dvd_card : p ∣ t.card := by
    rw [ht_card, ← CharP.cast_eq_zero_iff (ZMod p)]
    have h2 : MvPolynomial.eval x.1 (cwPoly s₀ (fun _ => (1 : ZMod p))) = 0 := x.2 2 (mem_univ _)
    rw [eval_cwPoly] at h2
    simpa [F] using h2
  have ht_le : t.card ≤ 3 * p - 2 := (Finset.card_le_card ht_sub).trans hs₀card.le
  rcases hp_dvd_card with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    have h1 := ht_ne.card_pos
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', mul_zero] at hm
    omega
  have hm_le : m ≤ 2 := by
    by_contra hm3
    have h3m : 3 ≤ m := by omega
    have hmul : 3 * p ≤ p * m := by nlinarith
    have hp2 := hp.two_le
    omega
  rcases Nat.le_succ_iff.mp hm_le with hm1 | hm2
  · have : m = 1 := by omega
    refine ⟨t, ht_sub.trans hs₀s, ht_ne, ?_, ht_sum⟩
    rw [hm, this, mul_one]
  · have hcard2p : t.card = 2 * p := by rw [hm, hm2, mul_comm]
    rcases ht_ne with ⟨u, hu⟩
    have herase_card : (t.erase u).card = 2 * p - 1 := by
      rw [Finset.card_erase_of_mem hu, hcard2p]
    obtain ⟨t₁, ht₁_sub, ht₁_ne, ht₁_sum⟩ := davenport_zmod_prime_sq hp a herase_card
    have ht₁_t : t₁ ⊆ t := ht₁_sub.trans (Finset.erase_subset u t)
    have ht₂_ne : (t \ t₁).Nonempty :=
      ⟨u, mem_sdiff.mpr ⟨hu, fun h => (Finset.notMem_erase u t) (ht₁_sub h)⟩⟩
    have ht₂_sum : ∑ i ∈ t \ t₁, a i = 0 := by
      have h1 := Finset.sum_sdiff ht₁_t (f := a)
      rw [ht₁_sum, ht_sum, add_zero] at h1
      exact h1
    have hcards : t₁.card + (t \ t₁).card = 2 * p := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card ht₁_t, hcard2p]
    by_cases hle : t₁.card ≤ p
    · exact ⟨t₁, ht₁_t.trans (ht_sub.trans hs₀s), ht₁_ne, hle, ht₁_sum⟩
    · refine ⟨t \ t₁, (Finset.sdiff_subset.trans ht_sub).trans hs₀s, ht₂_ne, ?_, ht₂_sum⟩
      omega

/-- Davenport constant of ZMod d x ZMod e (with d | e) is at most d + e - 1 -/
theorem davenport_zmod_prod : ∀ d e : ℕ, 1 ≤ d → 1 ≤ e → d ∣ e →
    ∀ {ι : Type*} [DecidableEq ι] {s : Finset ι} (a : ι → ZMod d × ZMod e),
      d + e - 1 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro e hd he hde ι _ s a hs
    by_cases hd1 : d = 1
    · subst hd1
      have : NeZero e := ⟨by omega⟩
      by_contra hnone
      push Not at hnone
      have h0 : 0 ∉ subseqSumsOn s a := by
        rw [mem_subseqSumsOn_iff]
        rintro ⟨t, hts, hne, hsum⟩
        exact hnone t hts hne hsum
      have hle := card_subseqSumsOn_ge_card s a h0
      have hlt : (subseqSumsOn s a).card < Fintype.card (ZMod 1 × ZMod e) := by
        have hsub : subseqSumsOn s a ⊆ Finset.univ.erase 0 := by
          intro x hx; exact mem_erase.mpr ⟨fun h => h0 (h ▸ hx), mem_univ x⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ] at hc
        have hpos : 0 < Fintype.card (ZMod 1 × ZMod e) := Fintype.card_pos_iff.mpr ⟨0⟩
        omega
      have hcard : Fintype.card (ZMod 1 × ZMod e) = e := by simp
      omega
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      rcases hpd with ⟨d', hd_eq⟩
      have hpe : p ∣ e := dvd_trans ⟨d', hd_eq⟩ hde
      rcases hpe with ⟨e', he_eq⟩
      have hd'_pos : 1 ≤ d' := by
        by_contra h; have : d' = 0 := by omega
        rw [this, mul_zero] at hd_eq; omega
      have he'_pos : 1 ≤ e' := by
        by_contra h; have : e' = 0 := by omega
        rw [this, mul_zero] at he_eq; omega
      have hd'e' : d' ∣ e' := by
        rw [hd_eq, he_eq] at hde
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hde
      have hd'_lt : d' < d := by
        have hp2 := hp.two_le
        nlinarith
      let φ₁ : ZMod d →+ ZMod p := (ZMod.castHom ⟨d', hd_eq⟩ (ZMod p)).toAddMonoidHom
      let φ₂ : ZMod e →+ ZMod p := (ZMod.castHom ⟨e', he_eq⟩ (ZMod p)).toAddMonoidHom
      let φ : ZMod d × ZMod e →+ ZMod p × ZMod p := φ₁.prodMap φ₂
      let r := d' + e' - 1
      have hpull : ∀ m ≤ r - 1, ∃ 𝒜 : Finset (Finset ι), 𝒜.card = m ∧
          (𝒜 : Set (Finset ι)).Pairwise Disjoint ∧
          ∀ t ∈ 𝒜, t ⊆ s ∧ t.Nonempty ∧ t.card ≤ p ∧ φ (∑ i ∈ t, a i) = 0 := by
        intro m
        induction m with
        | zero => intro _; exact ⟨∅, by simp⟩
        | succ m ihm =>
          intro hm
          obtain ⟨𝒜, h𝒜c, h𝒜d, h𝒜⟩ := ihm (Nat.le_of_succ_le hm)
          have hrem : 3 * p - 2 ≤ (s \ 𝒜.biUnion id).card := by
            have hbi : (𝒜.biUnion id).card ≤ m * p := by
              calc (𝒜.biUnion id).card ≤ ∑ t ∈ 𝒜, t.card := Finset.card_biUnion_le
                _ ≤ ∑ _t ∈ 𝒜, p := Finset.sum_le_sum fun t ht => (h𝒜 t ht).2.2.1
                _ = m * p := by simp [h𝒜c]
            have hle_sdiff : s.card - (𝒜.biUnion id).card ≤ (s \ 𝒜.biUnion id).card :=
              Finset.le_card_sdiff _ _
            have hlen : p * (d' + e') - 1 ≤ s.card := by
              rw [mul_add, ← hd_eq, ← he_eq]; exact hs
            have hp2 := hp.two_le
            have h3 : 3 ≤ d' + e' - m := by omega
            have hmul : 3 * p ≤ (d' + e' - m) * p := Nat.mul_le_mul_right p h3
            have hsub_mul : (d' + e' - m) * p = p * (d' + e') - m * p := by
              rw [Nat.sub_mul, mul_comm (d' + e') p]
            omega
          obtain ⟨t₀, ht₀_sub, ht₀_ne, ht₀_le, ht₀_sum⟩ := eta_zmod_prime_sq hp (φ ∘ a) hrem
          have ht₀_notMem : t₀ ∉ 𝒜 := by
            intro hmem
            rcases ht₀_ne with ⟨x, hx⟩
            have hx1 : x ∉ 𝒜.biUnion id := (mem_sdiff.mp (ht₀_sub hx)).2
            exact hx1 (mem_biUnion.mpr ⟨t₀, hmem, hx⟩)
          refine ⟨𝒜.cons t₀ ht₀_notMem, by rw [card_cons, h𝒜c], ?_, ?_⟩
          · simp only [cons_eq_insert, coe_insert, Set.pairwise_insert_of_symm, mem_coe, ne_eq]
            exact ⟨h𝒜d, fun t ht _ =>
              Finset.sdiff_disjoint.mono ht₀_sub (Finset.subset_biUnion_of_mem id ht)⟩
          · simp only [cons_eq_insert, mem_insert, forall_eq_or_imp]
            refine ⟨⟨ht₀_sub.trans Finset.sdiff_subset, ht₀_ne, ht₀_le, ?_⟩, h𝒜⟩
            simpa [map_sum] using ht₀_sum
      obtain ⟨𝒜, h𝒜c, h𝒜d, h𝒜⟩ := hpull (r - 1) le_rfl
      have hrem_last : 2 * p - 1 ≤ (s \ 𝒜.biUnion id).card := by
        have hbi : (𝒜.biUnion id).card ≤ (r - 1) * p := by
          calc (𝒜.biUnion id).card ≤ ∑ t ∈ 𝒜, t.card := Finset.card_biUnion_le
            _ ≤ ∑ _t ∈ 𝒜, p := Finset.sum_le_sum fun t ht => (h𝒜 t ht).2.2.1
            _ = (r - 1) * p := by simp [h𝒜c]
        have hle_sdiff : s.card - (𝒜.biUnion id).card ≤ (s \ 𝒜.biUnion id).card :=
          Finset.le_card_sdiff _ _
        have hlen : p * (d' + e') - 1 ≤ s.card := by
          rw [mul_add, ← hd_eq, ← he_eq]; exact hs
        have hsub_mul : (d' + e' - (r - 1)) * p = p * (d' + e') - (r - 1) * p := by
          rw [Nat.sub_mul, mul_comm (d' + e') p]
        have h2 : d' + e' - (r - 1) = 2 := by omega
        rw [h2] at hsub_mul
        omega
      obtain ⟨s_last, hs_last_sub, hs_last_card⟩ := Finset.exists_subset_card_eq hrem_last
      obtain ⟨t_last, ht_last_sub, ht_last_ne, ht_last_sum⟩ :=
        davenport_zmod_prime_sq hp (φ ∘ a) hs_last_card
      have ht_last_sdiff : t_last ⊆ s \ 𝒜.biUnion id := ht_last_sub.trans hs_last_sub
      have ht_last_notMem : t_last ∉ 𝒜 := by
        intro hmem
        rcases ht_last_ne with ⟨x, hx⟩
        exact (mem_sdiff.mp (ht_last_sdiff hx)).2 (mem_biUnion.mpr ⟨t_last, hmem, hx⟩)
      let ℬ : Finset (Finset ι) := 𝒜.cons t_last ht_last_notMem
      have hℬ_card : ℬ.card = d' + e' - 1 := by
        rw [card_cons, h𝒜c]; omega
      have hℬ_disj : (ℬ : Set (Finset ι)).Pairwise Disjoint := by
        simp only [ℬ, cons_eq_insert, coe_insert, Set.pairwise_insert_of_symm, mem_coe, ne_eq]
        exact ⟨h𝒜d, fun t ht _ =>
          Finset.sdiff_disjoint.mono ht_last_sdiff (Finset.subset_biUnion_of_mem id ht)⟩
      have hℬ_prop : ∀ t ∈ ℬ, t ⊆ s ∧ t.Nonempty ∧ φ (∑ i ∈ t, a i) = 0 := by
        intro t ht
        simp only [ℬ, cons_eq_insert, mem_insert] at ht
        rcases ht with rfl | ht
        · exact ⟨ht_last_sdiff.trans Finset.sdiff_subset, ht_last_ne,
            by simpa [map_sum] using ht_last_sum⟩
        · exact ⟨(h𝒜 t ht).1, (h𝒜 t ht).2.1, (h𝒜 t ht).2.2.2⟩
      have : NeZero d := ⟨by omega⟩
      have : NeZero e := ⟨by omega⟩
      have : NeZero d' := ⟨by omega⟩
      have : NeZero e' := ⟨by omega⟩
      let lift1 : ZMod d' →+ ZMod d :=
        { toFun := fun x => ((p * x.val : ℕ) : ZMod d)
          map_zero' := by simp
          map_add' := fun x y => by
            have h1 : (x + y).val = (x.val + y.val) % d' := ZMod.val_add x y
            rw [h1, ← Nat.cast_add, ← mul_add]
            rw [ZMod.natCast_eq_natCast_iff']
            have hmod : p * ((x.val + y.val) % d') % (p * d') = p * (x.val + y.val) % (p * d') := by
              rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
            rw [hd_eq]
            exact hmod }
      let lift2 : ZMod e' →+ ZMod e :=
        { toFun := fun x => ((p * x.val : ℕ) : ZMod e)
          map_zero' := by simp
          map_add' := fun x y => by
            have h1 : (x + y).val = (x.val + y.val) % e' := ZMod.val_add x y
            rw [h1, ← Nat.cast_add, ← mul_add]
            rw [ZMod.natCast_eq_natCast_iff']
            have hmod : p * ((x.val + y.val) % e') % (p * e') = p * (x.val + y.val) % (p * e') := by
              rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
            rw [he_eq]
            exact hmod }
      let lift : ZMod d' × ZMod e' →+ ZMod d × ZMod e := lift1.prodMap lift2
      have hsurj_ker : ∀ z : ZMod d × ZMod e, φ z = 0 → ∃ w : ZMod d' × ZMod e', lift w = z := by
        rintro ⟨z₁, z₂⟩ hz
        have hz1 : φ₁ z₁ = 0 := congrArg Prod.fst hz
        have hz2 : φ₂ z₂ = 0 := congrArg Prod.snd hz
        have hpz1 : p ∣ z₁.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hcast : ((z₁.val : ℕ) : ZMod p) = φ₁ z₁ := by
            have := map_natCast (ZMod.castHom ⟨d', hd_eq⟩ (ZMod p)) z₁.val
            rw [ZMod.natCast_zmod_val] at this
            exact this.symm
          rw [hcast, hz1]
        have hpz2 : p ∣ z₂.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hcast : ((z₂.val : ℕ) : ZMod p) = φ₂ z₂ := by
            have := map_natCast (ZMod.castHom ⟨e', he_eq⟩ (ZMod p)) z₂.val
            rw [ZMod.natCast_zmod_val] at this
            exact this.symm
          rw [hcast, hz2]
        rcases hpz1 with ⟨q₁, hq₁⟩
        rcases hpz2 with ⟨q₂, hq₂⟩
        have hq1_lt : q₁ < d' := by
          have := ZMod.val_lt z₁; rw [hq₁, hd_eq] at this
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        have hq2_lt : q₂ < e' := by
          have := ZMod.val_lt z₂; rw [hq₂, he_eq] at this
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        refine ⟨((q₁ : ZMod d'), (q₂ : ZMod e')), ?_⟩
        ext
        · change ((p * ((q₁ : ZMod d').val) : ℕ) : ZMod d) = z₁
          rw [ZMod.val_natCast_of_lt hq1_lt, ← hq₁, ZMod.natCast_zmod_val]
        · change ((p * ((q₂ : ZMod e').val) : ℕ) : ZMod e) = z₂
          rw [ZMod.val_natCast_of_lt hq2_lt, ← hq₂, ZMod.natCast_zmod_val]
      let b : Finset ι → ZMod d' × ZMod e' := fun t =>
        if h : φ (∑ i ∈ t, a i) = 0 then (hsurj_ker _ h).choose else 0
      have hb_spec : ∀ t ∈ ℬ, lift (b t) = ∑ i ∈ t, a i := by
        intro t ht
        have h0 := (hℬ_prop t ht).2.2
        simp only [b, h0, dite_true]
        exact (hsurj_ker _ h0).choose_spec
      obtain ⟨𝒞, h𝒞_sub, h𝒞_ne, h𝒞_sum⟩ :=
        ih d' hd'_lt e' hd'_pos he'_pos hd'e' b (le_of_eq hℬ_card.symm)
      refine ⟨𝒞.biUnion (fun x => x), ?_, ?_, ?_⟩
      · exact Finset.biUnion_subset.mpr fun t ht => (hℬ_prop t (h𝒞_sub ht)).1
      · rcases h𝒞_ne with ⟨t, ht⟩
        rcases (hℬ_prop t (h𝒞_sub ht)).2.1 with ⟨x, hx⟩
        exact ⟨x, mem_biUnion.mpr ⟨t, ht, hx⟩⟩
      · rw [Finset.sum_biUnion (hℬ_disj.mono h𝒞_sub)]
        calc ∑ t ∈ 𝒞, ∑ i ∈ t, a i = ∑ t ∈ 𝒞, lift (b t) :=
              Finset.sum_congr rfl fun t ht => (hb_spec t (h𝒞_sub ht)).symm
          _ = lift (∑ t ∈ 𝒞, b t) := (map_sum lift b 𝒞).symm
          _ = lift 0 := by rw [h𝒞_sum]
          _ = 0 := map_zero lift

lemma davenport_rankLeTwo {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : HasRankLeTwo G) {k : ℕ} (a : Fin k → G) (h0 : 0 ∉ subseqSums a) :
    k + 1 < coExp G + AddMonoid.exponent G := by
  obtain ⟨hd, he, hde, _, ⟨eqv⟩⟩ := rankLeTwo_params hG
  by_contra hge
  have hle : coExp G + AddMonoid.exponent G - 1 ≤ (Finset.univ : Finset (Fin k)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, _, hne, hsum⟩ := davenport_zmod_prod (coExp G) (AddMonoid.exponent G) hd he hde
    (eqv ∘ a) hle
  have h0' : 0 ∈ subseqSums (eqv ∘ a) := (mem_subseqSums_iff _ 0).mpr ⟨t, hne, hsum⟩
  exact (zero_notMem_subseqSums_comp_addEquiv eqv a).mpr h0 h0'

end Davenport

/-! ### Section 4: Pixton-Yuan Boundary Lemmas (Lemmas 2.7, 2.8, 2.9) -/

section Boundary

/-- Lemma 2.7 (Pixton Lemma 4.3): For generating X ⊆ G \ {0} and nonempty proper A ⊂ G,
    |X| ≤ ∑_{x ∈ X} |(x +ᵥ A) \ A|. -/
lemma sum_card_vadd_sdiff_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X A : Finset G) (h0 : 0 ∉ X) (hgen : AddSubgroup.closure (X : Set G) = ⊤)
    (hne : A.Nonempty) (hproper : A ≠ Finset.univ) :
    X.card ≤ ∑ x ∈ X, ((x +ᵥ A) \ A).card := by
  classical
  let H : AddSubgroup G :=
    { carrier := {g : G | g +ᵥ A = A}
      zero_mem' := zero_vadd G A
      add_mem' := fun {g₁ g₂} h₁ h₂ => by
        change (g₁ + g₂) +ᵥ A = A
        rw [add_vadd, h₂, h₁]
      neg_mem' := fun {g} hg => by
        change (-g) +ᵥ A = A
        calc (-g) +ᵥ A = (-g) +ᵥ (g +ᵥ A) := by rw [hg]
          _ = ((-g) + g) +ᵥ A := (add_vadd _ _ _).symm
          _ = A := by rw [neg_add_cancel, zero_vadd] }
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    rcases hne with ⟨a, ha⟩
    have hex : ∃ b : G, b ∉ A := by
      by_contra hall
      push Not at hall
      exact hproper (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨b, hb⟩
    have hmem : b - a ∈ H := htop ▸ trivial
    have hstab : (b - a) +ᵥ A = A := hmem
    have hbA : b ∈ (b - a) +ᵥ A := by
      rw [Finset.mem_vadd_finset]
      exact ⟨a, ha, by simp [vadd_eq_add]⟩
    rw [hstab] at hbA
    exact hb hbA
  let Xout := X.filter (fun x => x ∉ H)
  let Xin := X.filter (fun x => x ∈ H)
  have hXout_ne : Xout.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : (X : Set G) ⊆ (H : Set G) := by
      intro x hx
      by_contra hxH
      have : x ∈ Xout := mem_filter.mpr ⟨hx, hxH⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    have htop_le : (⊤ : AddSubgroup G) ≤ H := by
      rw [← hgen]
      exact (AddSubgroup.closure_le H).mpr hsub
    exact hH_ne_top (top_unique htop_le)
  have hXin_le : Xin.card ≤ Fintype.card H - 1 := by
    let Hfin : Finset G := Finset.univ.filter (fun g : G => g ∈ H)
    have hHcard : Fintype.card H = Hfin.card := Fintype.card_subtype _
    have hsub : Xin ⊆ Hfin.erase 0 := by
      intro x hx
      rcases mem_filter.mp hx with ⟨hxX, hxH⟩
      exact mem_erase.mpr ⟨fun he => h0 (he ▸ hxX), mem_filter.mpr ⟨mem_univ _, hxH⟩⟩
    have h0H : (0 : G) ∈ Hfin := mem_filter.mpr ⟨mem_univ _, H.zero_mem⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h0H, ← hHcard] at hc
    exact hc
  have hbound_out : ∀ x ∈ Xout, Fintype.card H ≤ ((x +ᵥ A) \ A).card := by
    intro x hx
    have hxH : x ∉ H := (mem_filter.mp hx).2
    have hdiff_ne : ((x +ᵥ A) \ A).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have heq : x +ᵥ A = A :=
        Finset.eq_of_subset_of_card_le hemp (by rw [Finset.card_vadd_finset])
      exact hxH heq
    rcases hdiff_ne with ⟨y₀, hy₀⟩
    rcases mem_sdiff.mp hy₀ with ⟨hy₀1, hy₀2⟩
    let emb : H → G := fun h => h.1 + y₀
    have hemb_inj : Function.Injective emb := fun h₁ h₂ heq =>
      Subtype.ext (add_right_cancel heq)
    have hemb_mem : ∀ h : H, emb h ∈ (x +ᵥ A) \ A := by
      intro h
      have hh : h.1 +ᵥ A = A := h.2
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · rcases Finset.mem_vadd_finset.mp hy₀1 with ⟨a, ha, rfl⟩
        rw [Finset.mem_vadd_finset]
        have ha' : h.1 + a ∈ A := by
          rw [← hh, Finset.mem_vadd_finset]
          exact ⟨a, ha, rfl⟩
        refine ⟨h.1 + a, ha', ?_⟩
        simp only [emb, vadd_eq_add]; abel
      · intro hyA
        have hneg : (-h.1) +ᵥ A = A := H.neg_mem h.2
        have : y₀ ∈ (-h.1) +ᵥ A := by
          rw [Finset.mem_vadd_finset]
          exact ⟨h.1 + y₀, hyA, by simp [vadd_eq_add]⟩
        rw [hneg] at this
        exact hy₀2 this
    calc Fintype.card H = (Finset.univ.image emb).card := by
            rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
      _ ≤ ((x +ᵥ A) \ A).card := Finset.card_le_card (by
            intro z hz; rcases mem_image.mp hz with ⟨h, _, rfl⟩; exact hemb_mem h)
  have hsum : Xout.card * Fintype.card H ≤ ∑ x ∈ X, ((x +ᵥ A) \ A).card := by
    calc Xout.card * Fintype.card H = ∑ _x ∈ Xout, Fintype.card H := by simp
      _ ≤ ∑ x ∈ Xout, ((x +ᵥ A) \ A).card := Finset.sum_le_sum hbound_out
      _ ≤ ∑ x ∈ X, ((x +ᵥ A) \ A).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ X)
  have hpart : Xout.card + Xin.card = X.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := X) (p := fun x => x ∈ H)
  have hXout_pos : 1 ≤ Xout.card := hXout_ne.card_pos
  have hH_pos : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  have hXin_lt : Xin.card + 1 ≤ Fintype.card H := by omega
  nlinarith

/-- Lemma 2.8 (Pixton Lemma 4.4): Layer-cake sum bound for f : G → ℕ -/
lemma sum_natSub_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (h0 : 0 ∉ X) (hgen : AddSubgroup.closure (X : Set G) = ⊤)
    (f : G → ℕ) (g_min g_max : G) :
    (f g_max - f g_min) * X.card ≤ ∑ x ∈ X, ∑ g : G, (f (g + x) - f g) := by
  classical
  let T := Finset.Ioc (f g_min) (f g_max)
  have hT_card : T.card = f g_max - f g_min := Nat.card_Ioc (f g_min) (f g_max)
  have hstep : ∀ t ∈ T, X.card ≤ ∑ x ∈ X,
      (Finset.univ.filter fun g : G => t ≤ f (g + x) ∧ ¬ t ≤ f g).card := by
    intro t ht
    rcases Finset.mem_Ioc.mp ht with ⟨hgt, hle⟩
    let At := Finset.univ.filter fun g : G => t ≤ f g
    have hne : At.Nonempty := ⟨g_max, mem_filter.mpr ⟨mem_univ _, hle⟩⟩
    have hprop : At ≠ Finset.univ := by
      intro heq
      have : g_min ∈ At := heq ▸ mem_univ g_min
      have := (mem_filter.mp this).2
      omega
    have h27 := sum_card_vadd_sdiff_ge X At h0 hgen hne hprop
    refine h27.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro x _
    rw [card_vadd_sdiff_neg_eq]
    congr 1
    ext g
    simp only [mem_sdiff, Finset.mem_vadd_finset, At, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hng⟩
      refine ⟨?_, hng⟩
      simpa [vadd_eq_add] using hy
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g + x, h1, by simp [vadd_eq_add]⟩, h2⟩
  calc (f g_max - f g_min) * X.card
      = ∑ _t ∈ T, X.card := by simp [hT_card]
    _ ≤ ∑ t ∈ T, ∑ x ∈ X, (Finset.univ.filter fun g : G => t ≤ f (g + x) ∧ ¬ t ≤ f g).card :=
        Finset.sum_le_sum hstep
    _ = ∑ x ∈ X, ∑ t ∈ T, ∑ g : G, if (t ≤ f (g + x) ∧ ¬ t ≤ f g) then 1 else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.card_filter]
    _ = ∑ x ∈ X, ∑ g : G, ∑ t ∈ T, if (t ≤ f (g + x) ∧ ¬ t ≤ f g) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ ≤ ∑ x ∈ X, ∑ g : G, (f (g + x) - f g) := by
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro g _
        rw [← Finset.card_filter]
        have hsub : T.filter (fun t => t ≤ f (g + x) ∧ ¬ t ≤ f g) ⊆
            Finset.Ioc (f g) (f (g + x)) := by
          intro t ht
          rcases mem_filter.mp ht with ⟨_, h1, h2⟩
          exact Finset.mem_Ioc.mpr ⟨by omega, h1⟩
        exact (Finset.card_le_card hsub).trans (le_of_eq (Nat.card_Ioc _ _))

/-- Complement preserves |(x +ᵥ A) \ A| -/
lemma card_vadd_sdiff_compl {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) :
    ((x +ᵥ (Finset.univ \ A)) \ (Finset.univ \ A)).card = ((x +ᵥ A) \ A).card := by
  have heq : (x +ᵥ (Finset.univ \ A)) \ (Finset.univ \ A) = A \ (x +ᵥ A) := by
    ext y
    simp only [mem_sdiff, Finset.mem_vadd_finset, mem_univ, true_and, not_not]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hyA⟩
      refine ⟨hyA, ?_⟩
      rintro ⟨w, hw, hzw⟩
      have : z = w := add_left_cancel hzw.symm
      exact hz (this ▸ hw)
    · rintro ⟨hyA, hny⟩
      refine ⟨⟨(-x) + y, ?_, by simp [vadd_eq_add]⟩, hyA⟩
      intro hmem
      exact hny ⟨(-x) + y, hmem, by simp [vadd_eq_add]⟩
  rw [heq]
  have h1 : (A \ (x +ᵥ A)).card + (A ∩ (x +ᵥ A)).card = A.card :=
    Finset.card_sdiff_add_card_inter A (x +ᵥ A)
  have h2 : ((x +ᵥ A) \ A).card + ((x +ᵥ A) ∩ A).card = A.card := by
    have := Finset.card_sdiff_add_card_inter (x +ᵥ A) A
    rwa [Finset.card_vadd_finset] at this
  rw [Finset.inter_comm] at h1
  omega

/-- Lemma 2.9 (Yuan 2009): Boundary bound implies min(|A|, |G \ A|) <= m^2 -/
lemma min_card_le_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (hm : 1 ≤ m) (X Y A : Finset G)
    (h0 : 0 ∉ X) (hgen : AddSubgroup.closure (X : Set G) = ⊤) (hYX : Y ⊆ X)
    (hbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ m)
    (H : AddSubgroup G) [Fintype H] [Fintype (G ⧸ H)]
    (hH_def : H = AddSubgroup.closure (Y : Set G))
    (hH_card : m + 1 ≤ Fintype.card H)
    (hQ_card : m + 1 ≤ Fintype.card (G ⧸ H)) :
    min A.card (Finset.univ \ A).card ≤ m * m := by
  classical
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  have hπ_zero : ∀ h : H, π h.1 = 0 := fun h => (QuotientAddGroup.eq_zero_iff h.1).mpr h.2
  -- Helper: prove B.card ≤ m^2 whenever B satisfies the boundary bound AND every coset has < |H| elements
  have hcore : ∀ B : Finset G,
      (∀ x ∈ X, ((x +ᵥ B) \ B).card ≤ m) →
      (∀ g : G ⧸ H, (B.filter fun a => π a = g).card < Fintype.card H) →
      (∀ g₁ g₂ : G ⧸ H, (B.filter fun a => π a = g₁).card - (B.filter fun a => π a = g₂).card ≤ m) →
      B.card ≤ m * m := by
    intro B hB_bd hB_lt hB_osc
    let f : G ⧸ H → ℕ := fun g => (B.filter fun a => π a = g).card
    let supp := Finset.univ.filter fun g : G ⧸ H => 0 < f g
    -- Y_H generates H
    let YH : Finset H := Finset.univ.filter fun h : H => h.1 ∈ Y
    have hYH_0 : (0 : H) ∉ YH := by
      intro hmem
      exact h0 (hYX (mem_filter.mp hmem).2)
    have hYH_gen : AddSubgroup.closure (YH : Set H) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      have hx' : x ∈ AddSubgroup.closure (Y : Set G) := hH_def ▸ hx
      have hmap : (AddSubgroup.closure (YH : Set H)).map H.subtype = AddSubgroup.closure (Y : Set G) := by
        rw [AddMonoidHom.map_closure]
        congr 1
        ext z
        simp only [Set.mem_image, Finset.mem_coe, YH, mem_filter, mem_univ, true_and,
          AddSubgroup.coe_subtype]
        constructor
        · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
        · intro hz
          have hzH : z ∈ H := hH_def ▸ AddSubgroup.subset_closure hz
          exact ⟨⟨z, hzH⟩, hz, rfl⟩
      rw [← hmap] at hx'
      rcases hx' with ⟨⟨w, hw⟩, hw_mem, hwx⟩
      have heq : (⟨w, hw⟩ : H) = ⟨x, hx⟩ := Subtype.ext hwx
      exact heq ▸ hw_mem
    have hYH_ne : YH.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have htop : (⊤ : AddSubgroup H) = ⊥ := by
        rw [← hYH_gen, hemp, Finset.coe_empty, AddSubgroup.closure_empty]
      have hle1 : Fintype.card H ≤ 1 := by
        have hsub : ∀ x y : H, x = y := by
          intro x y
          have hx0 : x ∈ (⊥ : AddSubgroup H) := htop ▸ trivial
          have hy0 : y ∈ (⊥ : AddSubgroup H) := htop ▸ trivial
          rw [AddSubgroup.mem_bot] at hx0 hy0
          rw [hx0, hy0]
        have : Subsingleton H := ⟨hsub⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr this
      omega
    -- For each g ∈ supp, apply Lemma 2.7 in H
    have hper_g : ∀ g ∈ supp, YH.card ≤ ∑ y ∈ YH,
        (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card := by
      intro g hg
      have hfg_pos : 0 < f g := (mem_filter.mp hg).2
      have hfg_lt : f g < Fintype.card H := hB_lt g
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective H g
      change 0 < f (π r) at hfg_pos
      change f (π r) < Fintype.card H at hfg_lt
      let Bg : Finset H := Finset.univ.filter fun h : H => r + h.1 ∈ B
      have hBg_card : Bg.card = f (π r) := by
        refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
        · intro h hh
          refine mem_filter.mpr ⟨(mem_filter.mp hh).2, ?_⟩
          rw [map_add, hπ_zero h, add_zero]
        · intro h₁ _ h₂ _ heq
          exact Subtype.ext (add_left_cancel heq)
        · intro a ha
          rcases mem_filter.mp ha with ⟨haB, haπ⟩
          have hsub : a - r ∈ H := by
            rw [← QuotientAddGroup.eq_zero_iff]
            change π (a - r) = 0
            rw [map_sub, haπ, sub_self]
          exact ⟨⟨a - r, hsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [add_sub_cancel] using haB⟩,
            add_sub_cancel r a⟩
      have hBg_ne : Bg.Nonempty := Finset.card_pos.mp (hBg_card ▸ hfg_pos)
      have hBg_prop : Bg ≠ Finset.univ := by
        intro heq
        have : Bg.card = Fintype.card H := by rw [heq, Finset.card_univ]
        omega
      have h27 := sum_card_vadd_sdiff_ge YH Bg hYH_0 hYH_gen hBg_ne hBg_prop
      refine h27.trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro y _
      refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
      · intro h hh
        rcases mem_sdiff.mp hh with ⟨h1, h2⟩
        rcases Finset.mem_vadd_finset.mp h1 with ⟨w, hw, rfl⟩
        have hwB : r + w.1 ∈ B := (mem_filter.mp hw).2
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_vadd_finset]
          exact ⟨r + w.1, hwB, by simp only [vadd_eq_add, AddSubgroup.coe_add]; abel⟩
        · intro hmem
          exact h2 (mem_filter.mpr ⟨mem_univ _, hmem⟩)
        · change π (r + (y +ᵥ w).1) = π r
          rw [map_add, hπ_zero (y +ᵥ w), add_zero]
      · intro h₁ _ h₂ _ heq
        exact Subtype.ext (add_left_cancel heq)
      · intro a ha
        rcases mem_filter.mp ha with ⟨ha_diff, haπ⟩
        rcases mem_sdiff.mp ha_diff with ⟨ha1, ha2⟩
        rcases Finset.mem_vadd_finset.mp ha1 with ⟨b, hbB, rfl⟩
        have hsub : (y.1 +ᵥ b) - r ∈ H := by
          rw [← QuotientAddGroup.eq_zero_iff]
          change π ((y.1 +ᵥ b) - r) = 0
          rw [map_sub, haπ, sub_self]
        have hbsub : b - r ∈ H := by
          have : b - r = ((y.1 +ᵥ b) - r) - y.1 := by simp [vadd_eq_add]; abel
          rw [this]
          exact H.sub_mem hsub y.2
        refine ⟨⟨(y.1 +ᵥ b) - r, hsub⟩, mem_sdiff.mpr ⟨?_, ?_⟩, add_sub_cancel r _⟩
        · rw [Finset.mem_vadd_finset]
          refine ⟨⟨b - r, hbsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [add_sub_cancel] using hbB⟩, ?_⟩
          apply Subtype.ext
          simp only [vadd_eq_add, AddSubgroup.coe_add]; abel
        · intro hmem
          have : r + ((y.1 +ᵥ b) - r) ∈ B := (mem_filter.mp hmem).2
          rw [add_sub_cancel] at this
          exact ha2 this
    have hsupp_mul : supp.card * YH.card ≤ m * YH.card := by
      calc supp.card * YH.card = ∑ _g ∈ supp, YH.card := by simp
        _ ≤ ∑ g ∈ supp, ∑ y ∈ YH, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card :=
            Finset.sum_le_sum hper_g
        _ = ∑ y ∈ YH, ∑ g ∈ supp, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card :=
            Finset.sum_comm
        _ ≤ ∑ y ∈ YH, ∑ g : G ⧸ H, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card := by
            apply Finset.sum_le_sum; intro y _
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ supp)
        _ = ∑ y ∈ YH, ((y.1 +ᵥ B) \ B).card := by
            apply Finset.sum_congr rfl; intro y _
            exact Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _) |>.symm
        _ ≤ ∑ _y ∈ YH, m := by
            apply Finset.sum_le_sum; intro y hy
            exact hB_bd y.1 (hYX (mem_filter.mp hy).2)
        _ = m * YH.card := by simp [mul_comm]
    have hsupp_le : supp.card ≤ m := Nat.le_of_mul_le_mul_right hsupp_mul hYH_ne.card_pos
    -- Since |G / H| >= m + 1 > supp.card, some g₀ has f g₀ = 0
    have hex0 : ∃ g₀ : G ⧸ H, f g₀ = 0 := by
      by_contra hall
      push Not at hall
      have hsupp_eq : supp = Finset.univ := by
        ext g
        simp only [supp, mem_filter, mem_univ, true_and, iff_true]
        exact Nat.pos_of_ne_zero (hall g)
      have hcard_eq : supp.card = Fintype.card (G ⧸ H) := by rw [hsupp_eq, Finset.card_univ]
      omega
    rcases hex0 with ⟨g₀, hg₀⟩
    have hf_le : ∀ g : G ⧸ H, f g ≤ m := by
      intro g
      have hosc' : f g - f g₀ ≤ m := hB_osc g g₀
      omega
    calc B.card = ∑ g : G ⧸ H, f g := Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ = ∑ g ∈ supp, f g := by
          symm
          apply Finset.sum_subset (Finset.subset_univ supp)
          intro g _ hgn
          simp only [supp, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hgn
          exact hgn
      _ ≤ ∑ _g ∈ supp, m := Finset.sum_le_sum (fun g _ => hf_le g)
      _ = supp.card * m := by simp
      _ ≤ m * m := Nat.mul_le_mul_right m hsupp_le
  -- Now prove oscillation bound f g_max - f g_min ≤ m for A using Z = (X.image π).erase 0
  let f : G ⧸ H → ℕ := fun g => (A.filter fun a => π a = g).card
  let Z : Finset (G ⧸ H) := (X.image π).erase 0
  have hZ0 : (0 : G ⧸ H) ∉ Z := Finset.notMem_erase _ _
  have hZgen : AddSubgroup.closure (Z : Set (G ⧸ H)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    have hx : x ∈ AddSubgroup.closure (X : Set G) := hgen ▸ trivial
    have hmap : (AddSubgroup.closure (X : Set G)).map π ≤ AddSubgroup.closure (Z : Set (G ⧸ H)) := by
      rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨w, hw, rfl⟩
      by_cases h0w : π w = 0
      · rw [h0w]; exact AddSubgroup.zero_mem _
      · exact AddSubgroup.subset_closure (mem_erase.mpr ⟨h0w, mem_image.mpr ⟨w, hw, rfl⟩⟩)
    exact hmap ⟨x, hx, rfl⟩
  have hZne : Z.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : (⊤ : AddSubgroup (G ⧸ H)) = ⊥ := by
      rw [← hZgen, hemp, Finset.coe_empty, AddSubgroup.closure_empty]
    have hle1 : Fintype.card (G ⧸ H) ≤ 1 := by
      have : Subsingleton (G ⧸ H) := ⟨fun x y => by
        have hx : x ∈ (⊥ : AddSubgroup (G ⧸ H)) := htop ▸ trivial
        have hy : y ∈ (⊥ : AddSubgroup (G ⧸ H)) := htop ▸ trivial
        rw [AddSubgroup.mem_bot] at hx hy; rw [hx, hy]⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  have hQ_ne : (Finset.univ : Finset (G ⧸ H)).Nonempty := ⟨0, mem_univ 0⟩
  obtain ⟨g_min, _, hg_min⟩ := Finset.exists_min_image Finset.univ f hQ_ne
  obtain ⟨g_max, _, hg_max⟩ := Finset.exists_max_image Finset.univ f hQ_ne
  have hosc_mul : (f g_max - f g_min) * Z.card ≤ m * Z.card := by
    have h28 := sum_natSub_ge Z hZ0 hZgen f g_min g_max
    refine h28.trans ?_
    calc ∑ z ∈ Z, ∑ g : G ⧸ H, (f (g + z) - f g)
        ≤ ∑ _z ∈ Z, m := by
          apply Finset.sum_le_sum
          intro z hz
          rcases mem_image.mp (Finset.mem_of_mem_erase hz) with ⟨x, hxX, rfl⟩
          have hper : ∀ g : G ⧸ H, f (g + π x) - f g ≤
              ((((-x) +ᵥ A) \ A).filter fun a => π a = g).card := by
            intro g
            have hshift : f (g + π x) = (((-x) +ᵥ A).filter fun a => π a = g).card := by
              refine Finset.card_bij (fun a _ => (-x) + a) ?_ ?_ ?_
              · intro a ha
                rcases mem_filter.mp ha with ⟨haA, haπ⟩
                refine mem_filter.mpr ⟨Finset.mem_vadd_finset.mpr ⟨a, haA, rfl⟩, ?_⟩
                rw [map_add, map_neg, haπ]; abel
              · intro a₁ _ a₂ _ heq; exact add_left_cancel heq
              · intro b hb
                rcases mem_filter.mp hb with ⟨hbv, hbπ⟩
                rcases Finset.mem_vadd_finset.mp hbv with ⟨a, haA, rfl⟩
                refine ⟨a, mem_filter.mpr ⟨haA, ?_⟩, rfl⟩
                have : π (-x) + π a = g := by simpa [vadd_eq_add, map_add] using hbπ
                rw [map_neg] at this
                calc π a = (π a + (-π x)) + π x := by abel
                  _ = (-π x + π a) + π x := by abel
                  _ = g + π x := by rw [this]
            rw [hshift]
            have hcard_le : (((-x) +ᵥ A).filter fun a => π a = g).card -
                (A.filter fun a => π a = g).card ≤
                ((((-x) +ᵥ A).filter fun a => π a = g) \ (A.filter fun a => π a = g)).card :=
              Finset.le_card_sdiff _ _
            have hsdiff_eq : (((-x) +ᵥ A).filter fun a => π a = g) \ (A.filter fun a => π a = g) =
                (((-x) +ᵥ A) \ A).filter fun a => π a = g := by
              ext a; simp only [mem_sdiff, mem_filter]; tauto
            rw [hsdiff_eq] at hcard_le
            exact hcard_le
          calc ∑ g : G ⧸ H, (f (g + π x) - f g)
              ≤ ∑ g : G ⧸ H, ((((-x) +ᵥ A) \ A).filter fun a => π a = g).card :=
                Finset.sum_le_sum (fun g _ => hper g)
            _ = (((-x) +ᵥ A) \ A).card :=
                (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
            _ = ((x +ᵥ A) \ A).card := (card_vadd_sdiff_neg_eq A x).symm
            _ ≤ m := hbd x hxX
      _ = m * Z.card := by simp [mul_comm]
  have hosc : f g_max - f g_min ≤ m := Nat.le_of_mul_le_mul_right hosc_mul hZne.card_pos
  -- Each coset has size |H|
  have hcoset_card : ∀ g : G ⧸ H, (Finset.univ.filter fun a : G => π a = g).card = Fintype.card H := by
    intro g
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective H g
    symm
    refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
    · intro h _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change π (r + h.1) = π r
      rw [map_add, hπ_zero h, add_zero]
    · intro h₁ _ h₂ _ heq; exact Subtype.ext (add_left_cancel heq)
    · intro a ha
      have haπ : π a = π r := (mem_filter.mp ha).2
      have hsub : a - r ∈ H := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change π (a - r) = 0; rw [map_sub, haπ, sub_self]
      exact ⟨⟨a - r, hsub⟩, mem_univ _, add_sub_cancel r a⟩
  have hf_le_H : ∀ g : G ⧸ H, f g ≤ Fintype.card H := by
    intro g
    rw [← hcoset_card g]
    exact Finset.card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
  by_cases hlt : f g_max < Fintype.card H
  · have hA : A.card ≤ m * m := hcore A hbd
      (fun g => lt_of_le_of_lt (hg_max g (mem_univ g)) hlt)
      (fun g₁ g₂ => by
        change f g₁ - f g₂ ≤ m
        have h1 := hg_max g₁ (mem_univ g₁)
        have h2 := hg_min g₂ (mem_univ g₂)
        omega)
    exact (min_le_left _ _).trans hA
  · -- f g_max = |H|, so f g_min >= |H| - m >= 1, so complement A' has f'(g) = |H| - f(g) < |H|
    have hfg_min_pos : 1 ≤ f g_min := by
      have := hf_le_H g_max
      omega
    let A' := Finset.univ \ A
    have hf'_eq : ∀ g : G ⧸ H, (A'.filter fun a => π a = g).card = Fintype.card H - f g := by
      intro g
      have hdisj : Disjoint (A'.filter fun a => π a = g) (A.filter fun a => π a = g) := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      have hunion : (A'.filter fun a => π a = g) ∪ (A.filter fun a => π a = g) =
          Finset.univ.filter fun a : G => π a = g := by
        ext a; simp only [mem_union, mem_filter, A', mem_sdiff, mem_univ, true_and]; tauto
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcoset_card g] at hc
      change Fintype.card H = (A'.filter fun a => π a = g).card + f g at hc
      omega
    have hA' : A'.card ≤ m * m := hcore A'
      (fun x hx => by rw [card_vadd_sdiff_compl]; exact hbd x hx)
      (fun g => by
        rw [hf'_eq g]
        have h1 := hg_min g (mem_univ g)
        have h2 := hf_le_H g
        omega)
      (fun g₁ g₂ => by
        rw [hf'_eq g₁, hf'_eq g₂]
        have h1 := hg_max g₁ (mem_univ g₁)
        have h2 := hg_min g₁ (mem_univ g₁)
        have h3 := hg_max g₂ (mem_univ g₂)
        have h4 := hg_min g₂ (mem_univ g₂)
        have h5 := hf_le_H g₁
        have h6 := hf_le_H g₂
        omega)
    exact (min_le_right _ _).trans hA'

end Boundary

/-! ### Section 5: The single small case G = ZMod 5 x ZMod 5, length 7 -/

section ZMod5Sq

/-- 64-case finite lemma: any triple of nonzero elements in ZMod 5 with at least one in {1,4}
    and at least one in {2,3} has nonempty subset sums covering {1,2,3,4}. -/
private lemma zmod5_pair_triple_cover (a b c : ZMod 5)
    (ha : a = 1 ∨ a = 4) (hb : b = 2 ∨ b = 3) (hc : c ≠ 0) (x : ZMod 5) (hx : x ≠ 0) :
    x = a ∨ x = b ∨ x = c ∨ x = a + b ∨ x = a + c ∨ x = b + c ∨ x = a + b + c := by
  have hcases : ∀ y : ZMod 5, y ≠ 0 → y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by
    intro y hy; fin_cases y
    · exact absurd rfl hy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hcases c hc with rfl | rfl | rfl | rfl <;>
    rcases hcases x hx with rfl | rfl | rfl | rfl <;> decide

private lemma zmod5_triple_cover :
    ∀ u v w : ZMod 5, u ≠ 0 → v ≠ 0 → w ≠ 0 →
      (u = 1 ∨ u = 4 ∨ v = 1 ∨ v = 4 ∨ w = 1 ∨ w = 4) →
      (u = 2 ∨ u = 3 ∨ v = 2 ∨ v = 3 ∨ w = 2 ∨ w = 3) →
      ∀ x : ZMod 5, x ≠ 0 →
        x = u ∨ x = v ∨ x = w ∨ x = u + v ∨ x = u + w ∨ x = v + w ∨ x = u + v + w := by
  intro u v w hu hv hw h14 h23 x hx
  have h1 : (u = 1 ∨ u = 4) ∨ (v = 1 ∨ v = 4) ∨ (w = 1 ∨ w = 4) := by
    rcases h14 with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have h2 : (u = 2 ∨ u = 3) ∨ (v = 2 ∨ v = 3) ∨ (w = 2 ∨ w = 3) := by
    rcases h23 with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hdisj : ∀ z : ZMod 5, (z = 1 ∨ z = 4) → (z = 2 ∨ z = 3) → False := by
    intro z h1' h2'; rcases h1' with rfl | rfl <;> rcases h2' with h | h <;> revert h <;> decide
  rcases h1 with hu1 | hv1 | hw1 <;> rcases h2 with hu2 | hv2 | hw2
  · exact False.elim (hdisj u hu1 hu2)
  · exact zmod5_pair_triple_cover u v w hu1 hv2 hw x hx
  · have := zmod5_pair_triple_cover u w v hu1 hw2 hv x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · have := zmod5_pair_triple_cover v u w hv1 hu2 hw x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · exact False.elim (hdisj v hv1 hv2)
  · have := zmod5_pair_triple_cover v w u hv1 hw2 hu x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · have := zmod5_pair_triple_cover w u v hw1 hu2 hv x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · have := zmod5_pair_triple_cover w v u hw1 hv2 hu x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · exact False.elim (hdisj w hw1 hw2)

/-- 5-tuple lemma in ZMod 5: any 5 nonzero elements with multiplicity <= 2 contain an opposite pair
    whose complement has nonempty subset sums covering all of ZMod 5 \ {0}. -/
private lemma zmod5_five_tuple (c : Fin 5 → ZMod 5) (h0 : ∀ i, c i ≠ 0)
    (hmul : ∀ v : ZMod 5, (Finset.univ.filter fun i => c i = v).card ≤ 2) :
    ∃ i j : Fin 5, i ≠ j ∧ c i + c j = 0 ∧
      ∀ x : ZMod 5, x ≠ 0 → ∃ I ⊆ (Finset.univ.erase i).erase j,
        I.Nonempty ∧ ∑ k ∈ I, c k = x := by
  let S1 := Finset.univ.filter fun i : Fin 5 => c i = 1
  let S4 := Finset.univ.filter fun i : Fin 5 => c i = 4
  let S2 := Finset.univ.filter fun i : Fin 5 => c i = 2
  let S3 := Finset.univ.filter fun i : Fin 5 => c i = 3
  have hsum5 : S1.card + S4.card + S2.card + S3.card = 5 := by
    have hdisj14 : Disjoint S1 S4 := by
      rw [Finset.disjoint_left]; intro i h1 h4
      have hc1 : c i = 1 := (mem_filter.mp h1).2
      have hc4 : c i = 4 := (mem_filter.mp h4).2
      rw [hc1] at hc4; revert hc4; decide
    have hdisj23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro i h2 h3
      have hc2 : c i = 2 := (mem_filter.mp h2).2
      have hc3 : c i = 3 := (mem_filter.mp h3).2
      rw [hc2] at hc3; revert hc3; decide
    have hdisjA : Disjoint (S1 ∪ S4) (S2 ∪ S3) := by
      rw [Finset.disjoint_left]; intro i hA hB
      simp only [mem_union, S1, S4, S2, S3, mem_filter, mem_univ, true_and] at hA hB
      rcases hA with h | h <;> rcases hB with h' | h' <;> rw [h] at h' <;> revert h' <;> decide
    have hunion : (S1 ∪ S4) ∪ (S2 ∪ S3) = Finset.univ := by
      ext i
      simp only [mem_union, S1, S4, S2, S3, mem_filter, mem_univ, true_and, iff_true]
      have hi := h0 i
      generalize c i = z at hi
      revert z hi; decide
    have hc := Finset.card_union_of_disjoint hdisjA
    rw [Finset.card_union_of_disjoint hdisj14, Finset.card_union_of_disjoint hdisj23,
      hunion, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have h1le : S1.card ≤ 2 := hmul 1
  have h4le : S4.card ≤ 2 := hmul 4
  have h2le : S2.card ≤ 2 := hmul 2
  have h3le : S3.card ≤ 2 := hmul 3
  -- Helper: given i ≠ j with c i + c j = 0, if remaining 3 elements hit both {1,4} and {2,3}, done!
  have hfrom_pair : ∀ i j : Fin 5, i ≠ j → c i + c j = 0 →
      (∃ k ∈ (Finset.univ.erase i).erase j, c k = 1 ∨ c k = 4) →
      (∃ k ∈ (Finset.univ.erase i).erase j, c k = 2 ∨ c k = 3) →
      ∃ i j : Fin 5, i ≠ j ∧ c i + c j = 0 ∧
        ∀ x : ZMod 5, x ≠ 0 → ∃ I ⊆ (Finset.univ.erase i).erase j,
          I.Nonempty ∧ ∑ k ∈ I, c k = x := by
    intro i j hij hadd hhit14 hhit23
    let R := (Finset.univ.erase i).erase j
    have hRcard : R.card = 3 := by
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    obtain ⟨p, q, r, hpq, hpr, hqr, hReq⟩ := Finset.card_eq_three.mp hRcard
    have hpR : p ∈ R := hReq ▸ by simp
    have hqR : q ∈ R := hReq ▸ by simp
    have hrR : r ∈ R := hReq ▸ by simp
    have h14 : c p = 1 ∨ c p = 4 ∨ c q = 1 ∨ c q = 4 ∨ c r = 1 ∨ c r = 4 := by
      rcases hhit14 with ⟨k, hk, hck⟩
      have hk' : k ∈ R := hk
      rw [hReq] at hk'
      simp only [mem_insert, mem_singleton] at hk'
      rcases hk' with rfl | rfl | rfl <;> rcases hck with h | h <;> simp [h]
    have h23 : c p = 2 ∨ c p = 3 ∨ c q = 2 ∨ c q = 3 ∨ c r = 2 ∨ c r = 3 := by
      rcases hhit23 with ⟨k, hk, hck⟩
      have hk' : k ∈ R := hk
      rw [hReq] at hk'
      simp only [mem_insert, mem_singleton] at hk'
      rcases hk' with rfl | rfl | rfl <;> rcases hck with h | h <;> simp [h]
    refine ⟨i, j, hij, hadd, ?_⟩
    intro x hx
    have hcov := zmod5_triple_cover (c p) (c q) (c r) (h0 p) (h0 q) (h0 r) h14 h23 x hx
    rcases hcov with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{p}, Finset.singleton_subset_iff.mpr hpR, ⟨p, by simp⟩, by simp⟩
    · exact ⟨{q}, Finset.singleton_subset_iff.mpr hqR, ⟨q, by simp⟩, by simp⟩
    · exact ⟨{r}, Finset.singleton_subset_iff.mpr hrR, ⟨r, by simp⟩, by simp⟩
    · exact ⟨{p, q}, Finset.insert_subset hpR (Finset.singleton_subset_iff.mpr hqR), ⟨p, by simp⟩,
        by rw [Finset.sum_pair hpq]⟩
    · exact ⟨{p, r}, Finset.insert_subset hpR (Finset.singleton_subset_iff.mpr hrR), ⟨p, by simp⟩,
        by rw [Finset.sum_pair hpr]⟩
    · exact ⟨{q, r}, Finset.insert_subset hqR (Finset.singleton_subset_iff.mpr hrR), ⟨q, by simp⟩,
        by rw [Finset.sum_pair hqr]⟩
    · refine ⟨{p, q, r}, Finset.insert_subset hpR (Finset.insert_subset hqR
        (Finset.singleton_subset_iff.mpr hrR)), ⟨p, by simp⟩, ?_⟩
      rw [Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr, add_assoc]
  by_cases hA : 3 ≤ S1.card + S4.card
  · have h1pos : 0 < S1.card := by omega
    have h4pos : 0 < S4.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h1pos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h4pos
    have hci : c i = 1 := (mem_filter.mp hi).2
    have hcj : c j = 4 := (mem_filter.mp hj).2
    have hij : i ≠ j := by intro he; rw [he, hcj] at hci; revert hci; decide
    have hhit14 : ∃ k ∈ (Finset.univ.erase i).erase j, c k = 1 ∨ c k = 4 := by
      have hsub : ((S1 ∪ S4).erase i).erase j ⊆ (Finset.univ.erase i).erase j :=
        Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.subset_univ _))
      have hcard_pos : 0 < (((S1 ∪ S4).erase i).erase j).card := by
        have hdisj14 : Disjoint S1 S4 := by
          rw [Finset.disjoint_left]; intro k h1 h4
          have c1 := (mem_filter.mp h1).2; have c4 := (mem_filter.mp h4).2
          rw [c1] at c4; revert c4; decide
        have hiU : i ∈ S1 ∪ S4 := mem_union_left _ hi
        have hjU : j ∈ (S1 ∪ S4).erase i := mem_erase.mpr ⟨hij.symm, mem_union_right _ hj⟩
        rw [Finset.card_erase_of_mem hjU, Finset.card_erase_of_mem hiU,
          Finset.card_union_of_disjoint hdisj14]
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
      have hkU : k ∈ S1 ∪ S4 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      refine ⟨k, hsub hk, ?_⟩
      simp only [mem_union, S1, S4, mem_filter, mem_univ, true_and] at hkU
      exact hkU
    have hhit23 : ∃ k ∈ (Finset.univ.erase i).erase j, c k = 2 ∨ c k = 3 := by
      have hpos23 : 0 < (S2 ∪ S3).card := by
        have hdisj23 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]; intro k h2 h3
          have c2 := (mem_filter.mp h2).2; have c3 := (mem_filter.mp h3).2
          rw [c2] at c3; revert c3; decide
        rw [Finset.card_union_of_disjoint hdisj23]; omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos23
      simp only [mem_union, S2, S3, mem_filter, mem_univ, true_and] at hk
      have hki : k ≠ i := by
        intro he; subst he; rcases hk with h | h <;> rw [hci] at h <;> revert h <;> decide
      have hkj : k ≠ j := by
        intro he; subst he; rcases hk with h | h <;> rw [hcj] at h <;> revert h <;> decide
      exact ⟨k, mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ _⟩⟩, hk⟩
    exact hfrom_pair i j hij (by rw [hci, hcj]; decide) hhit14 hhit23
  · have hB : 3 ≤ S2.card + S3.card := by omega
    have h2pos : 0 < S2.card := by omega
    have h3pos : 0 < S3.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h2pos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h3pos
    have hci : c i = 2 := (mem_filter.mp hi).2
    have hcj : c j = 3 := (mem_filter.mp hj).2
    have hij : i ≠ j := by intro he; rw [he, hcj] at hci; revert hci; decide
    have hhit23 : ∃ k ∈ (Finset.univ.erase i).erase j, c k = 2 ∨ c k = 3 := by
      have hsub : ((S2 ∪ S3).erase i).erase j ⊆ (Finset.univ.erase i).erase j :=
        Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.subset_univ _))
      have hcard_pos : 0 < (((S2 ∪ S3).erase i).erase j).card := by
        have hdisj23 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]; intro k h2 h3
          have c2 := (mem_filter.mp h2).2; have c3 := (mem_filter.mp h3).2
          rw [c2] at c3; revert c3; decide
        have hiU : i ∈ S2 ∪ S3 := mem_union_left _ hi
        have hjU : j ∈ (S2 ∪ S3).erase i := mem_erase.mpr ⟨hij.symm, mem_union_right _ hj⟩
        rw [Finset.card_erase_of_mem hjU, Finset.card_erase_of_mem hiU,
          Finset.card_union_of_disjoint hdisj23]
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
      have hkU : k ∈ S2 ∪ S3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      refine ⟨k, hsub hk, ?_⟩
      simp only [mem_union, S2, S3, mem_filter, mem_univ, true_and] at hkU
      exact hkU
    have hhit14 : ∃ k ∈ (Finset.univ.erase i).erase j, c k = 1 ∨ c k = 4 := by
      have hpos14 : 0 < (S1 ∪ S4).card := by
        have hdisj14 : Disjoint S1 S4 := by
          rw [Finset.disjoint_left]; intro k h1 h4
          have c1 := (mem_filter.mp h1).2; have c4 := (mem_filter.mp h4).2
          rw [c1] at c4; revert c4; decide
        rw [Finset.card_union_of_disjoint hdisj14]; omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos14
      simp only [mem_union, S1, S4, mem_filter, mem_univ, true_and] at hk
      have hki : k ≠ i := by
        intro he; subst he; rcases hk with h | h <;> rw [hci] at h <;> revert h <;> decide
      have hkj : k ≠ j := by
        intro he; subst he; rcases hk with h | h <;> rw [hcj] at h <;> revert h <;> decide
      exact ⟨k, mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ _⟩⟩, hk⟩
    exact hfrom_pair i j hij (by rw [hci, hcj]; decide) hhit14 hhit23

/-- Iterated Cauchy-Davenport in ZMod 5: m nonzero elements give at least min 5 (m + 1) subset sums
    (including 0) -/
private lemma zmod5_subset_sums_card {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (c : ι → ZMod 5) (hc : ∀ i ∈ S, c i ≠ 0) :
    min 5 (S.card + 1) ≤ (insert 0 (subseqSumsOn S c)).card := by
  induction S using Finset.induction_on with
  | empty => simp [subseqSumsOn]
  | insert x S hx ih =>
    have hcS : ∀ i ∈ S, c i ≠ 0 := fun i hi => hc i (mem_insert_of_mem hi)
    have hih := ih hcS
    have hcx : c x ≠ 0 := hc x (mem_insert_self x S)
    let A := insert 0 (subseqSumsOn S c)
    let B : Finset (ZMod 5) := {0, c x}
    have hA_ne : A.Nonempty := ⟨0, mem_insert_self _ _⟩
    have hB_ne : B.Nonempty := ⟨0, by simp [B]⟩
    have hB_card : B.card = 2 := Finset.card_pair hcx.symm
    have hsub : A + B ⊆ insert 0 (subseqSumsOn (insert x S) c) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
      simp only [B, mem_insert, mem_singleton] at hb
      rcases mem_insert.mp ha with rfl | ha'
      · rcases hb with rfl | rfl
        · exact mem_insert_self _ _
        · rw [zero_add]
          exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
            ⟨{x}, by simp, ⟨x, by simp⟩, by simp⟩)
      · rcases (mem_subseqSumsOn_iff _ _ _).mp ha' with ⟨I, hIS, hIne, rfl⟩
        rcases hb with rfl | rfl
        · rw [add_zero]
          exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
            ⟨I, hIS.trans (Finset.subset_insert _ _), hIne, rfl⟩)
        · have hxI : x ∉ I := fun h => hx (hIS h)
          refine mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
            ⟨insert x I, Finset.insert_subset_insert x hIS, Finset.insert_nonempty _ _, ?_⟩)
          rw [Finset.sum_insert hxI, add_comm]
    have hcd := ZMod.cauchy_davenport (by decide : Nat.Prime 5) hA_ne hB_ne
    have hle := hcd.trans (Finset.card_le_card hsub)
    rw [hB_card] at hle
    dsimp only [A] at hle
    rw [Finset.card_insert_of_notMem hx]
    omega

private def zmod5Dirs : Finset (ZMod 5 × ZMod 5) :=
  {(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)}

private lemma zmod5Dirs_card : zmod5Dirs.card = 6 := by decide

private lemma zmod5Dirs_nz : ∀ d ∈ zmod5Dirs, d ≠ 0 := by
  intro d hd
  simp only [zmod5Dirs, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma zmod5Dirs_mem_one (u : ZMod 5) : (1, u) ∈ zmod5Dirs := by
  fin_cases u <;> decide

private lemma zmod5_eq_zero_or_mem_dirs (v : ZMod 5 × ZMod 5) (hv : v ≠ 0) :
    ∃ d ∈ zmod5Dirs, ∃ t : ZMod 5, v = t • d := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases v with ⟨x, y⟩
  by_cases hx : x = 0
  · refine ⟨(0, 1), by simp [zmod5Dirs], y, ?_⟩
    ext <;> simp [hx]
  · refine ⟨(1, x⁻¹ * y), zmod5Dirs_mem_one _, x, ?_⟩
    ext
    · simp
    · simp [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx]

set_option maxHeartbeats 400000 in
/-- Key special case: every zero-free sequence of length 7 in ZMod 5 x ZMod 5 has >= 19 sums -/
theorem zmod5_sq_len7 (a : Fin 7 → ZMod 5 × ZMod 5) (h0 : 0 ∉ subseqSums a) :
    19 ≤ (subseqSums a).card := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let dirs := zmod5Dirs
  have hdirs_ne : dirs.Nonempty := ⟨(0, 1), by simp [dirs, zmod5Dirs]⟩
  have hdirs_card : dirs.card = 6 := zmod5Dirs_card
  have hdirs_nz : ∀ d ∈ dirs, d ≠ 0 := zmod5Dirs_nz
  have hcover := zmod5_eq_zero_or_mem_dirs
  let lineOf (d : ZMod 5 × ZMod 5) : Finset (Fin 7) :=
    Finset.univ.filter fun i : Fin 7 => ∃ t : ZMod 5, a i = t • d
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := Finset.exists_max_image dirs (fun d => (lineOf d).card) hdirs_ne
  let S₁ := lineOf d₀
  let S₂ := Finset.univ \ S₁
  have hS1_ge2 : 2 ≤ S₁.card := by
    by_contra hlt
    have hle1 : ∀ d ∈ dirs, (lineOf d).card ≤ 1 := fun d hd => by
      have h1 : (lineOf d).card ≤ S₁.card := hd₀_max d hd
      omega
    have hcov : (Finset.univ : Finset (Fin 7)) ⊆ dirs.biUnion lineOf := by
      intro i _
      have hai : a i ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using h⟩)
      obtain ⟨d, hd, t, ht⟩ := hcover (a i) hai
      exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨mem_univ _, t, ht⟩⟩
    have hc : 7 ≤ (dirs.biUnion lineOf).card := by
      have := Finset.card_le_card hcov
      simpa using this
    have hbi : (dirs.biUnion lineOf).card ≤ 6 := by
      calc (dirs.biUnion lineOf).card ≤ ∑ d ∈ dirs, (lineOf d).card := Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ dirs, 1 := Finset.sum_le_sum hle1
        _ = 6 := by simp [hdirs_card]
    omega
  -- Linear form π : ZMod 5 x ZMod 5 →+ ZMod 5 with ker π = ZMod 5 • d₀
  let π : ZMod 5 × ZMod 5 →+ ZMod 5 :=
    { toFun := fun p => d₀.2 * p.1 - d₀.1 * p.2
      map_zero' := by simp
      map_add' := fun p q => by simp; ring }
  have hker_iff : ∀ p : ZMod 5 × ZMod 5, π p = 0 ↔ ∃ t : ZMod 5, p = t • d₀ := by
    intro ⟨x, y⟩
    have hd₀_nz : d₀ ≠ 0 := hdirs_nz d₀ hd₀_mem
    constructor
    · intro h
      change d₀.2 * x - d₀.1 * y = 0 at h
      have heq : d₀.2 * x = d₀.1 * y := sub_eq_zero.mp h
      by_cases h1 : d₀.1 = 0
      · have h2 : d₀.2 ≠ 0 := by intro h2; exact hd₀_nz (Prod.ext h1 h2)
        have hx0 : x = 0 := by
          rw [h1, zero_mul] at heq
          exact (mul_eq_zero.mp heq).resolve_left h2
        refine ⟨y * d₀.2⁻¹, ?_⟩
        ext
        · simp [hx0, h1]
        · simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ h2]
      · refine ⟨x * d₀.1⁻¹, ?_⟩
        ext
        · simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ h1]
        · simp only [Prod.smul_snd, smul_eq_mul]
          calc y = d₀.1⁻¹ * (d₀.1 * y) := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
            _ = d₀.1⁻¹ * (d₀.2 * x) := by rw [← heq]
            _ = x * d₀.1⁻¹ * d₀.2 := by ring
    · rintro ⟨t, h⟩
      have hx : x = t * d₀.1 := congrArg Prod.fst h
      have hy : y = t * d₀.2 := congrArg Prod.snd h
      change d₀.2 * x - d₀.1 * y = 0
      rw [hx, hy]; ring
  have hS1_mem : ∀ i : Fin 7, i ∈ S₁ ↔ π (a i) = 0 := fun i => by
    simp only [S₁, lineOf, mem_filter, mem_univ, true_and, hker_iff]
  have hS2_nz : ∀ i ∈ S₂, π (a i) ≠ 0 := by
    intro i hi hzero
    exact (mem_sdiff.mp hi).2 ((hS1_mem i).mpr hzero)
  have hS1_add_S2 : S₁.card + S₂.card = 7 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
    rw [add_comm, Finset.card_univ, Fintype.card_fin] at this
    exact this
  -- Zero-free on S1 and S2
  have h0_S1 : 0 ∉ subseqSumsOn S₁ a := fun h => h0 (subseqSumsOn_mono (Finset.subset_univ S₁) a h)
  have h0_S2 : 0 ∉ subseqSumsOn S₂ a := fun h => h0 (subseqSumsOn_mono (Finset.subset_univ S₂) a h)
  -- Coordinate along the line L = ker π: map L -> ZMod 5 injectively via t ↦ t • d₀
  have hline_inj : Function.Injective (fun t : ZMod 5 => t • d₀) := by
    intro t₁ t₂ heq
    have hd₀_nz : d₀ ≠ 0 := hdirs_nz d₀ hd₀_mem
    by_cases h1 : d₀.1 = 0
    · have h2 : d₀.2 ≠ 0 := fun h2 => hd₀_nz (Prod.ext h1 h2)
      have := congrArg Prod.snd heq
      simp only [Prod.smul_snd, smul_eq_mul] at this
      exact mul_right_cancel₀ h2 this
    · have := congrArg Prod.fst heq
      simp only [Prod.smul_fst, smul_eq_mul] at this
      exact mul_right_cancel₀ h1 this
  -- Pull back any finite set inside ker π to a Finset (ZMod 5) of the same card
  -- Key Cauchy-Davenport lemma for a coset fiber j ∈ ZMod 5:
  -- For j ≠ 0: if B_j = (subseqSumsOn S₂ a).filter (π · = j) is nonempty, then
  -- |(subseqSums a).filter (π · = j)| ≥ min 5 (|B_j| + |subseqSumsOn S₁ a|)
  -- For j = 0: |(subseqSums a).filter (π · = 0)| ≥ min 4 (|B_0| + |subseqSumsOn S₁ a|)
  -- (and always ≥ |subseqSumsOn S₁ a|)
  let A_fib (j : ZMod 5) : Finset (ZMod 5 × ZMod 5) := (subseqSums a).filter fun x => π x = j
  let B_fib (j : ZMod 5) : Finset (ZMod 5 × ZMod 5) := (subseqSumsOn S₂ a).filter fun x => π x = j
  have hsum_A : (subseqSums a).card = ∑ j : ZMod 5, (A_fib j).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  let U1 : Finset (ZMod 5) := Finset.univ.filter fun t : ZMod 5 =>
    t • d₀ ∈ insert 0 (subseqSumsOn S₁ a)
  have hU1_card : U1.card = (subseqSumsOn S₁ a).card + 1 := by
    have hbij : U1.card = (insert 0 (subseqSumsOn S₁ a)).card := by
      refine Finset.card_bij (fun t _ => t • d₀) (fun t ht => (mem_filter.mp ht).2)
        (fun _ _ _ _ h => hline_inj h) ?_
      intro x hx
      have hxπ : π x = 0 := by
        rcases mem_insert.mp hx with rfl | hx'
        · exact map_zero π
        · rcases (mem_subseqSumsOn_iff _ _ _).mp hx' with ⟨I, hIS1, _, rfl⟩
          rw [map_sum]
          exact Finset.sum_eq_zero fun i hi => (hS1_mem i).mp (hIS1 hi)
      obtain ⟨t, rfl⟩ := (hker_iff x).mp hxπ
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    rw [hbij, Finset.card_insert_of_notMem h0_S1]
  have hU1_ne : U1.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  have hS1_le4 : S₁.card ≤ 4 := by
    have h1 := card_subseqSumsOn_ge_card S₁ a h0_S1
    have h2 : U1.card ≤ 5 := (Finset.card_le_univ U1).trans (by simp)
    omega
  -- For any nonempty fiber B_fib j (j ≠ 0), |A_fib j| ≥ min 5 (|B_fib j| + |subseqSumsOn S₁ a|)
  have hCD_nz : ∀ j : ZMod 5, (B_fib j).Nonempty →
      min 5 ((B_fib j).card + (subseqSumsOn S₁ a).card) ≤ (A_fib j).card := by
    intro j ⟨b₀, hb₀⟩
    have hb₀π : π b₀ = j := (mem_filter.mp hb₀).2
    let V : Finset (ZMod 5) := Finset.univ.filter fun t : ZMod 5 => b₀ + t • d₀ ∈ B_fib j
    have hV_card : V.card = (B_fib j).card := by
      refine Finset.card_bij (fun t _ => b₀ + t • d₀) (fun t ht => (mem_filter.mp ht).2)
        (fun t₁ _ t₂ _ h => hline_inj (add_left_cancel h)) ?_
      intro b hb
      have hdiff : π (b - b₀) = 0 := by
        rw [map_sub, (mem_filter.mp hb).2, hb₀π, sub_self]
      obtain ⟨t, ht⟩ := (hker_iff (b - b₀)).mp hdiff
      have hbeq : b = b₀ + t • d₀ := by
        have := congrArg (b₀ + ·) ht; simpa using this
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, hbeq ▸ hb⟩, hbeq.symm⟩
    have hV_ne : V.Nonempty := Finset.card_pos.mp (by rw [hV_card]; exact Finset.Nonempty.card_pos ⟨b₀, hb₀⟩)
    have hcd := ZMod.cauchy_davenport (by decide : Nat.Prime 5) hV_ne hU1_ne
    have hmap_sub : (V + U1).image (fun t => b₀ + t • d₀) ⊆ A_fib j := by
      intro z hz
      rcases mem_image.mp hz with ⟨s, hs, rfl⟩
      rcases Finset.mem_add.mp hs with ⟨v, hv, u, hu, rfl⟩
      have hbv : b₀ + v • d₀ ∈ B_fib j := (mem_filter.mp hv).2
      rcases mem_filter.mp hbv with ⟨hbv_sum, hbv_π⟩
      rcases (mem_subseqSumsOn_iff _ _ _).mp hbv_sum with ⟨I₂, hI2, hI2_ne, hI2_eq⟩
      have hu_mem : u • d₀ ∈ insert 0 (subseqSumsOn S₁ a) := (mem_filter.mp hu).2
      have hπz : π (b₀ + (v + u) • d₀) = j := by
        rw [add_smul, ← add_assoc, map_add, hbv_π, (hker_iff _).mpr ⟨u, rfl⟩, add_zero]
      refine mem_filter.mpr ⟨?_, hπz⟩
      rcases mem_insert.mp hu_mem with hu0 | hu'
      · rw [add_smul, ← add_assoc, hu0, add_zero, ← hI2_eq]
        exact (mem_subseqSums_iff a _).mpr ⟨I₂, hI2_ne, rfl⟩
      · rcases (mem_subseqSumsOn_iff _ _ _).mp hu' with ⟨I₁, hI1, _, hI1_eq⟩
        have hdisj : Disjoint I₁ I₂ := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact (mem_sdiff.mp (hI2 hi2)).2 (hI1 hi1)
        refine (mem_subseqSums_iff a _).mpr ⟨I₁ ∪ I₂, hI2_ne.mono Finset.subset_union_right, ?_⟩
        rw [Finset.sum_union hdisj, hI1_eq, hI2_eq, add_smul]; abel
    have hinj : Function.Injective (fun t : ZMod 5 => b₀ + t • d₀) :=
      fun t₁ t₂ h => hline_inj (add_left_cancel h)
    have hcard_le : (V + U1).card ≤ (A_fib j).card := by
      rw [← Finset.card_image_of_injective (V + U1) hinj]
      exact Finset.card_le_card hmap_sub
    have := hcd.trans hcard_le
    rw [hV_card, hU1_card] at this
    omega
  -- Also for j = 0: |A_fib 0| >= |subseqSumsOn S₁ a|, and if B_fib 0 nonempty, |A_fib 0| + 1 >= min 5 (|B_fib 0| + |subseqSumsOn S₁ a| + 1)
  have hA0_ge : (subseqSumsOn S₁ a).card ≤ (A_fib 0).card := by
    apply Finset.card_le_card
    intro x hx
    refine mem_filter.mpr ⟨subseqSumsOn_mono (Finset.subset_univ S₁) a hx, ?_⟩
    rcases (mem_subseqSumsOn_iff _ _ _).mp hx with ⟨I, hIS1, _, rfl⟩
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => (hS1_mem i).mp (hIS1 hi)
  have hA0_cd : min 5 ((B_fib 0).card + (subseqSumsOn S₁ a).card + 1) ≤ (A_fib 0).card + 1 := by
    let V0 : Finset (ZMod 5) := Finset.univ.filter fun t : ZMod 5 => t • d₀ ∈ insert 0 (B_fib 0)
    have h0_not_B0 : (0 : ZMod 5 × ZMod 5) ∉ B_fib 0 := fun h => h0_S2 (mem_filter.mp h).1
    have hV0_card : V0.card = (B_fib 0).card + 1 := by
      have hbij : V0.card = (insert 0 (B_fib 0)).card := by
        refine Finset.card_bij (fun t _ => t • d₀) (fun t ht => (mem_filter.mp ht).2)
          (fun _ _ _ _ h => hline_inj h) ?_
        intro x hx
        have hxπ : π x = 0 := by
          rcases mem_insert.mp hx with rfl | hx'
          · exact map_zero π
          · exact (mem_filter.mp hx').2
        obtain ⟨t, rfl⟩ := (hker_iff x).mp hxπ
        exact ⟨t, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
      rw [hbij, Finset.card_insert_of_notMem h0_not_B0]
    have hV0_ne : V0.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
    have hcd := ZMod.cauchy_davenport (by decide : Nat.Prime 5) hV0_ne hU1_ne
    have hsub : (V0 + U1).image (fun t => t • d₀) ⊆ insert 0 (A_fib 0) := by
      intro z hz
      rcases mem_image.mp hz with ⟨s, hs, rfl⟩
      rcases Finset.mem_add.mp hs with ⟨v, hv, u, hu, rfl⟩
      have hv_mem : v • d₀ ∈ insert 0 (B_fib 0) := (mem_filter.mp hv).2
      have hu_mem : u • d₀ ∈ insert 0 (subseqSumsOn S₁ a) := (mem_filter.mp hu).2
      rcases mem_insert.mp hv_mem with hv0 | hv'
      · rcases mem_insert.mp hu_mem with hu0 | hu'
        · rw [add_smul, hv0, hu0, add_zero]; exact mem_insert_self _ _
        · rw [add_smul, hv0, zero_add]
          refine mem_insert_of_mem (mem_filter.mpr ⟨subseqSumsOn_mono (Finset.subset_univ S₁) a hu', ?_⟩)
          exact (hker_iff _).mpr ⟨u, rfl⟩
      · rcases (mem_subseqSumsOn_iff _ _ _).mp (mem_filter.mp hv').1 with ⟨I₂, hI2, hI2_ne, hI2_eq⟩
        rcases mem_insert.mp hu_mem with hu0 | hu'
        · rw [add_smul, hu0, add_zero]
          exact mem_insert_of_mem (mem_filter.mpr
            ⟨(mem_subseqSums_iff a _).mpr ⟨I₂, hI2_ne, hI2_eq⟩, (hker_iff _).mpr ⟨v, rfl⟩⟩)
        · rcases (mem_subseqSumsOn_iff _ _ _).mp hu' with ⟨I₁, hI1, _, hI1_eq⟩
          have hdisj : Disjoint I₁ I₂ := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            exact (mem_sdiff.mp (hI2 hi2)).2 (hI1 hi1)
          refine mem_insert_of_mem (mem_filter.mpr ⟨?_, (hker_iff _).mpr ⟨v + u, rfl⟩⟩)
          refine (mem_subseqSums_iff a _).mpr ⟨I₁ ∪ I₂, hI2_ne.mono Finset.subset_union_right, ?_⟩
          rw [Finset.sum_union hdisj, hI1_eq, hI2_eq, add_smul, add_comm]
    have h0_not_A0 : (0 : ZMod 5 × ZMod 5) ∉ A_fib 0 := fun h => h0 (mem_filter.mp h).1
    have hle : (V0 + U1).card ≤ (A_fib 0).card + 1 := by
      rw [← Finset.card_insert_of_notMem h0_not_A0, ← Finset.card_image_of_injective (V0 + U1) hline_inj]
      exact Finset.card_le_card hsub
    have := hcd.trans hle
    rw [hV0_card, hU1_card] at this
    omega
  -- Split on |S₁| ∈ {2, 3, 4}
  have hS1_cases : S₁.card = 4 ∨ S₁.card = 3 ∨ S₁.card = 2 := by omega
  rcases hS1_cases with h4 | h3 | h2
  · -- Case |S₁| = 4, |S₂| = 3
    have hSig1 : (subseqSumsOn S₁ a).card = 4 := by
      have h1 := card_subseqSumsOn_ge_card S₁ a h0_S1
      have h2 : U1.card ≤ 5 := (Finset.card_le_univ U1).trans (by simp)
      omega
    have hS2_card : S₂.card = 3 := by omega
    -- π(S₂) is zero-free in ZMod 5 (since Σ(S₁) = ker π \ {0})
    have h0_πS2 : 0 ∉ subseqSumsOn S₂ (π ∘ a) := by
      intro hmem
      rcases (mem_subseqSumsOn_iff _ _ _).mp hmem with ⟨I₂, hI2, hI2_ne, hsum⟩
      have hπ : π (∑ i ∈ I₂, a i) = 0 := by simpa [map_sum] using hsum
      have hx_nz : ∑ i ∈ I₂, a i ≠ 0 := fun he =>
        h0_S2 ((mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, he⟩)
      -- Since U1.card = 5, U1 = univ, so -(∑ I₂) ∈ subseqSumsOn S₁ a
      have hU1_univ : U1 = Finset.univ := Finset.eq_univ_of_card U1 (by simp [hU1_card, hSig1])
      obtain ⟨t, ht⟩ := (hker_iff (-(∑ i ∈ I₂, a i))).mp (by rw [map_neg, hπ, neg_zero])
      have ht_U1 : t ∈ U1 := hU1_univ ▸ mem_univ t
      have ht_mem : t • d₀ ∈ insert 0 (subseqSumsOn S₁ a) := (mem_filter.mp ht_U1).2
      rw [← ht] at ht_mem
      have hneg_mem : -(∑ i ∈ I₂, a i) ∈ subseqSumsOn S₁ a := by
        rcases mem_insert.mp ht_mem with h | h
        · exact absurd (neg_eq_zero.mp h) hx_nz
        · exact h
      rcases (mem_subseqSumsOn_iff _ _ _).mp hneg_mem with ⟨I₁, hI1, _, hI1_eq⟩
      have hdisj : Disjoint I₁ I₂ := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        exact (mem_sdiff.mp (hI2 hi2)).2 (hI1 hi1)
      have hzero : ∑ i ∈ I₁ ∪ I₂, a i = 0 := by
        rw [Finset.sum_union hdisj, hI1_eq, neg_add_cancel]
      exact h0 ((mem_subseqSums_iff a 0).mpr ⟨I₁ ∪ I₂, hI2_ne.mono Finset.subset_union_right, hzero⟩)
    have hπ_card : 3 ≤ (subseqSumsOn S₂ (π ∘ a)).card := by
      have := card_subseqSumsOn_ge_card S₂ (π ∘ a) h0_πS2
      omega
    have hne_fib : ∀ j ∈ subseqSumsOn S₂ (π ∘ a), (B_fib j).Nonempty := by
      intro j hj
      rcases (mem_subseqSumsOn_iff _ _ _).mp hj with ⟨I₂, hI2, hI2_ne, hsum⟩
      refine ⟨∑ i ∈ I₂, a i, mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, rfl⟩, ?_⟩⟩
      simpa [map_sum] using hsum
    have hsum_le : (A_fib 0).card + ∑ j ∈ subseqSumsOn S₂ (π ∘ a), (A_fib j).card ≤ (subseqSums a).card := by
      rw [hsum_A]
      have hsub : insert 0 (subseqSumsOn S₂ (π ∘ a)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun j => (A_fib j).card) hsub
      rwa [Finset.sum_insert h0_πS2] at this
    have hfib5 : ∀ j ∈ subseqSumsOn S₂ (π ∘ a), 5 ≤ (A_fib j).card := by
      intro j hj
      have hne := hne_fib j hj
      have hcd := hCD_nz j hne
      have hpos := hne.card_pos
      omega
    have hsum_nz : 3 * 5 ≤ ∑ j ∈ subseqSumsOn S₂ (π ∘ a), (A_fib j).card := by
      calc 3 * 5 ≤ (subseqSumsOn S₂ (π ∘ a)).card * 5 := Nat.mul_le_mul_right 5 hπ_card
        _ = ∑ _j ∈ subseqSumsOn S₂ (π ∘ a), 5 := by simp
        _ ≤ ∑ j ∈ subseqSumsOn S₂ (π ∘ a), (A_fib j).card := Finset.sum_le_sum hfib5
    omega
  · -- Case |S₁| = 3, |S₂| = 4
    have hSig1 : 3 ≤ (subseqSumsOn S₁ a).card := by
      have := card_subseqSumsOn_ge_card S₁ a h0_S1; omega
    have hS2_card : S₂.card = 4 := by omega
    have hcov5 : 5 ≤ (insert 0 (subseqSumsOn S₂ (π ∘ a))).card := by
      have := zmod5_subset_sums_card S₂ (π ∘ a) hS2_nz
      rw [hS2_card] at this
      exact this
    have huniv : insert 0 (subseqSumsOn S₂ (π ∘ a)) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _ |>.trans (by simp)) hcov5)
    have hfib4 : ∀ j : ZMod 5, j ≠ 0 → 4 ≤ (A_fib j).card := by
      intro j hj
      have hjmem : j ∈ subseqSumsOn S₂ (π ∘ a) := by
        have : j ∈ insert 0 (subseqSumsOn S₂ (π ∘ a)) := huniv ▸ mem_univ j
        exact (mem_insert.mp this).resolve_left hj
      rcases (mem_subseqSumsOn_iff _ _ _).mp hjmem with ⟨I₂, hI2, hI2_ne, hsum⟩
      have hne : (B_fib j).Nonempty :=
        ⟨∑ i ∈ I₂, a i, mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, rfl⟩,
          by simpa [map_sum] using hsum⟩⟩
      have hcd := hCD_nz j hne
      have hpos := hne.card_pos
      omega
    rw [hsum_A, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
    have hsum_nz : 4 * 4 ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card := by
      calc 4 * 4 = ∑ _j ∈ (Finset.univ.erase (0 : ZMod 5)), 4 := by simp
        _ ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card :=
            Finset.sum_le_sum fun j hj => hfib4 j (Finset.ne_of_mem_erase hj)
    omega
  · -- Case |S₁| = 2, |S₂| = 5
    have hS2_card : S₂.card = 5 := by omega
    -- Every nonzero coset j has B_fib j nonempty (by Cauchy-Davenport on S₂ of size 5)
    have hcov5 : insert 0 (subseqSumsOn S₂ (π ∘ a)) = Finset.univ := by
      have h := zmod5_subset_sums_card S₂ (π ∘ a) hS2_nz
      rw [hS2_card] at h
      have hle5 : (insert 0 (subseqSumsOn S₂ (π ∘ a))).card ≤ 5 :=
        (Finset.card_le_univ _).trans (by simp)
      exact Finset.eq_univ_of_card _ (by simp only [ZMod.card]; omega)
    have hB_ne_nz : ∀ j : ZMod 5, j ≠ 0 → (B_fib j).Nonempty := by
      intro j hj
      have hjmem : j ∈ subseqSumsOn S₂ (π ∘ a) :=
        (mem_insert.mp (hcov5 ▸ mem_univ j)).resolve_left hj
      rcases (mem_subseqSumsOn_iff _ _ _).mp hjmem with ⟨I₂, hI2, hI2_ne, hsum⟩
      exact ⟨∑ i ∈ I₂, a i, mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, rfl⟩,
        by simpa [map_sum] using hsum⟩⟩
    -- Check if |subseqSumsOn S₁ a| ≥ 3 (i.e. the two elements of S₁ are distinct)
    by_cases hSig1_ge3 : 3 ≤ (subseqSumsOn S₁ a).card
    · rw [hsum_A, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
      have hsum_nz : 4 * 4 ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card := by
        calc 4 * 4 = ∑ _j ∈ (Finset.univ.erase (0 : ZMod 5)), 4 := by simp
          _ ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card := by
              apply Finset.sum_le_sum; intro j hj
              have hne := hB_ne_nz j (Finset.ne_of_mem_erase hj)
              have hcd := hCD_nz j hne
              have hpos := hne.card_pos
              omega
      omega
    · have hSig1_ge2 : 2 ≤ (subseqSumsOn S₁ a).card := by
        have := card_subseqSumsOn_ge_card S₁ a h0_S1; omega
      -- Also B_fib 0 is nonempty because |S₂| = 5 = |ZMod 5| so π(S₂) cannot be zero-free
      have hB0_ne : (B_fib 0).Nonempty := by
        by_contra hemp
        have h0_πS2 : 0 ∉ subseqSumsOn S₂ (π ∘ a) := by
          intro hmem
          rcases (mem_subseqSumsOn_iff _ _ _).mp hmem with ⟨I₂, hI2, hI2_ne, hsum⟩
          exact hemp ⟨∑ i ∈ I₂, a i, mem_filter.mpr
            ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, rfl⟩, by simpa [map_sum] using hsum⟩⟩
        have hle := card_subseqSumsOn_ge_card S₂ (π ∘ a) h0_πS2
        have hlt : (subseqSumsOn S₂ (π ∘ a)).card ≤ 4 := by
          have hsub : subseqSumsOn S₂ (π ∘ a) ⊆ Finset.univ.erase 0 :=
            fun x hx => mem_erase.mpr ⟨fun h => h0_πS2 (h ▸ hx), mem_univ _⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card] at hc
          exact hc
        omega
      -- Every j has |A_fib j| ≥ 3, and if |B_fib j| ≥ 2 then |A_fib j| ≥ 4!
      have hA_ge3 : ∀ j : ZMod 5, 3 ≤ (A_fib j).card := by
        intro j
        by_cases hj : j = 0
        · subst hj
          have hpos := hB0_ne.card_pos
          omega
        · have hne := hB_ne_nz j hj
          have hcd := hCD_nz j hne
          have hpos := hne.card_pos
          omega
      have hA_ge4 : ∀ j : ZMod 5, 2 ≤ (B_fib j).card → 4 ≤ (A_fib j).card := by
        intro j hBj
        by_cases hj : j = 0
        · subst hj; omega
        · have hne : (B_fib j).Nonempty := Finset.card_pos.mp (by omega)
          have hcd := hCD_nz j hne
          omega
      -- Subcase 1: exists i ≠ j in S₂ with π(a i) = π(a j) and a i ≠ a j
      by_cases hex_pair : ∃ i ∈ S₂, ∃ j ∈ S₂, i ≠ j ∧ π (a i) = π (a j) ∧ a i ≠ a j
      · rcases hex_pair with ⟨i, hi, j, hj, hij, hπeq, hane⟩
        let S₃ := (S₂.erase i).erase j
        have hS3_card : S₃.card = 3 := by
          rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩),
              Finset.card_erase_of_mem hi, hS2_card]
        let U := (insert 0 (subseqSumsOn S₃ (π ∘ a))).image (fun s => π (a i) + s)
        have hU_card : 4 ≤ U.card := by
          rw [Finset.card_image_of_injective _ (add_right_injective (π (a i)))]
          have hcd := zmod5_subset_sums_card S₃ (π ∘ a)
            (fun k hk => hS2_nz k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
          rw [hS3_card] at hcd
          omega
        have hU_ge2 : ∀ u ∈ U, 2 ≤ (B_fib u).card := by
          intro u hu
          rcases mem_image.mp hu with ⟨s, hs, rfl⟩
          rcases mem_insert.mp hs with rfl | hs'
          · rw [add_zero]
            have hsub : ({a i, a j} : Finset _) ⊆ B_fib (π (a i)) := by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨{i}, by simp [hi], ⟨i, by simp⟩, by simp⟩, rfl⟩
              · exact mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨{j}, by simp [hj], ⟨j, by simp⟩, by simp⟩, hπeq.symm⟩
            calc 2 = ({a i, a j} : Finset _).card := (Finset.card_pair hane).symm
              _ ≤ (B_fib (π (a i))).card := Finset.card_le_card hsub
          · rcases (mem_subseqSumsOn_iff _ _ _).mp hs' with ⟨I, hIS3, _, hIsum⟩
            have hiI : i ∉ I := fun h => (Finset.notMem_erase i S₂) (Finset.mem_of_mem_erase (hIS3 h))
            have hjI : j ∉ I := fun h => (Finset.notMem_erase j (S₂.erase i)) (hIS3 h)
            have hIS2 : I ⊆ S₂ := hIS3.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
            let x₁ := a i + ∑ k ∈ I, a k
            let x₂ := a j + ∑ k ∈ I, a k
            have hx12 : x₁ ≠ x₂ := fun h => hane (add_right_cancel h)
            have hx1 : x₁ ∈ B_fib (π (a i) + s) := by
              refine mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr
                ⟨insert i I, Finset.insert_subset hi hIS2, Finset.insert_nonempty _ _, by rw [Finset.sum_insert hiI]⟩, ?_⟩
              simp only [x₁, map_add, map_sum]; rw [← hIsum]; rfl
            have hx2 : x₂ ∈ B_fib (π (a i) + s) := by
              refine mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr
                ⟨insert j I, Finset.insert_subset hj hIS2, Finset.insert_nonempty _ _, by rw [Finset.sum_insert hjI]⟩, ?_⟩
              simp only [x₂, map_add, map_sum]; rw [hπeq, ← hIsum]; rfl
            have hsub : ({x₁, x₂} : Finset _) ⊆ B_fib (π (a i) + s) := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            calc 2 = ({x₁, x₂} : Finset _).card := (Finset.card_pair hx12).symm
              _ ≤ (B_fib (π (a i) + s)).card := Finset.card_le_card hsub
        -- ∑_{j} |A_fib j| = ∑_{j ∈ U} |A_fib j| + ∑_{j ∉ U} |A_fib j| >= 4*|U| + 3*(5 - |U|) = 15 + |U| >= 19!
        rw [hsum_A]
        have hpart : ∑ j : ZMod 5, (A_fib j).card =
            (∑ j ∈ U, (A_fib j).card) + ∑ j ∈ Finset.univ \ U, (A_fib j).card := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
        rw [hpart]
        have h1 : U.card * 4 ≤ ∑ j ∈ U, (A_fib j).card := by
          calc U.card * 4 = ∑ _j ∈ U, 4 := by simp
            _ ≤ ∑ j ∈ U, (A_fib j).card := Finset.sum_le_sum fun j hj => hA_ge4 j (hU_ge2 j hj)
        have h2 : (Finset.univ \ U).card * 3 ≤ ∑ j ∈ Finset.univ \ U, (A_fib j).card := by
          calc (Finset.univ \ U).card * 3 = ∑ _j ∈ Finset.univ \ U, 3 := by simp
            _ ≤ ∑ j ∈ Finset.univ \ U, (A_fib j).card := Finset.sum_le_sum fun j _ => hA_ge3 j
        have hcard_sum : U.card + (Finset.univ \ U).card = 5 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
          rw [add_comm, Finset.card_univ, ZMod.card] at this
          exact this
        omega
      · -- Subcase 2: whenever i, j ∈ S₂ have π(a i) = π(a j), we have a i = a j.
        push Not at hex_pair
        let e5 : S₂ ≃ Fin 5 := S₂.equivFinOfCardEq hS2_card
        let c : Fin 5 → ZMod 5 := fun k => π (a (e5.symm k).1)
        have hc0 : ∀ k : Fin 5, c k ≠ 0 := fun k => hS2_nz (e5.symm k).1 (e5.symm k).2
        have hcmul : ∀ v : ZMod 5, (Finset.univ.filter fun k : Fin 5 => c k = v).card ≤ 2 := by
          intro v
          by_cases hemp : (Finset.univ.filter fun k : Fin 5 => c k = v).Nonempty
          · rcases hemp with ⟨k₀, hk₀⟩
            have hck₀ : c k₀ = v := (mem_filter.mp hk₀).2
            let i₀ := (e5.symm k₀).1
            have hi₀_nz : a i₀ ≠ 0 := fun h =>
              h0 ((mem_subseqSums_iff a 0).mpr ⟨{i₀}, ⟨i₀, by simp⟩, by simpa using h⟩)
            obtain ⟨d, hd_mem, t, ht⟩ := hcover (a i₀) hi₀_nz
            have hsub_line : ((Finset.univ.filter fun k : Fin 5 => c k = v).image
                (fun k => (e5.symm k).1)) ⊆ lineOf d := by
              intro idx hidx
              rcases mem_image.mp hidx with ⟨k, hk, rfl⟩
              have hck : c k = v := (mem_filter.mp hk).2
              have hπeq : π (a (e5.symm k).1) = π (a i₀) := hck.trans hck₀.symm
              have haeq : a (e5.symm k).1 = a i₀ := by
                by_cases he : (e5.symm k).1 = i₀
                · rw [he]
                · exact hex_pair (e5.symm k).1 (e5.symm k).2 i₀ (e5.symm k₀).2 he hπeq
              exact mem_filter.mpr ⟨mem_univ _, t, haeq.trans ht⟩
            have hinj : Function.Injective (fun k : Fin 5 => (e5.symm k).1) :=
              fun k₁ k₂ h => e5.symm.injective (Subtype.ext h)
            calc (Finset.univ.filter fun k : Fin 5 => c k = v).card
                = ((Finset.univ.filter fun k : Fin 5 => c k = v).image (fun k => (e5.symm k).1)).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ (lineOf d).card := Finset.card_le_card hsub_line
              _ ≤ S₁.card := hd₀_max d hd_mem
              _ = 2 := h2
          · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega
        obtain ⟨k₁, k₂, hk12, hcadd, hcov_rem⟩ := zmod5_five_tuple c hc0 hcmul
        let i₁ := (e5.symm k₁).1
        let i₂ := (e5.symm k₂).1
        have hi12 : i₁ ≠ i₂ := fun h => hk12 (e5.symm.injective (Subtype.ext h))
        let t_elt := a i₁ + a i₂
        have ht_nz : t_elt ≠ 0 := by
          intro hzero
          have hpair : ∑ idx ∈ ({i₁, i₂} : Finset (Fin 7)), a idx = 0 := by
            rw [Finset.sum_pair hi12]; exact hzero
          exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i₁, i₂}, ⟨i₁, by simp⟩, hpair⟩)
        have ht_π : π t_elt = 0 := by
          change π (a i₁ + a i₂) = 0; rw [map_add]; exact hcadd
        -- For every nonzero x ∈ ZMod 5, |B_fib x| ≥ 2 (using s and s + t_elt)
        have hB_ge2_nz : ∀ x : ZMod 5, x ≠ 0 → 2 ≤ (B_fib x).card := by
          intro x hx
          obtain ⟨J, hJ_sub, hJ_ne, hJ_sum⟩ := hcov_rem x hx
          let I : Finset (Fin 7) := J.image (fun k => (e5.symm k).1)
          have hinj : Function.Injective (fun k : Fin 5 => (e5.symm k).1) :=
            fun k₁' k₂' h => e5.symm.injective (Subtype.ext h)
          have hI_S2 : I ⊆ S₂ := by
            intro idx hidx; rcases mem_image.mp hidx with ⟨k, _, rfl⟩; exact (e5.symm k).2
          have hI_ne : I.Nonempty := hJ_ne.image _
          have hi1I : i₁ ∉ I := by
            intro hmem
            rcases mem_image.mp hmem with ⟨k, hk, heq⟩
            have hk_eq : k = k₁ := hinj heq
            exact (Finset.notMem_erase k₁ Finset.univ) (Finset.mem_of_mem_erase (hJ_sub (hk_eq ▸ hk)))
          have hi2I : i₂ ∉ I := by
            intro hmem
            rcases mem_image.mp hmem with ⟨k, hk, heq⟩
            have hk_eq : k = k₂ := hinj heq
            exact (Finset.notMem_erase k₂ (Finset.univ.erase k₁)) (hJ_sub (hk_eq ▸ hk))
          let s := ∑ idx ∈ I, a idx
          have hs_π : π s = x := by
            simp only [s, I, map_sum, Finset.sum_image (fun _ _ _ _ h => hinj h)]
            exact hJ_sum
          have hs_mem : s ∈ B_fib x :=
            mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I, hI_S2, hI_ne, rfl⟩, hs_π⟩
          have hst_mem : s + t_elt ∈ B_fib x := by
            have hdisj : Disjoint ({i₁, i₂} : Finset (Fin 7)) I := by
              rw [Finset.disjoint_left]; intro idx hidx
              simp only [mem_insert, mem_singleton] at hidx
              rcases hidx with rfl | rfl <;> assumption
            have hsub_u : ({i₁, i₂} : Finset (Fin 7)) ∪ I ⊆ S₂ :=
              Finset.union_subset
                (Finset.insert_subset (e5.symm k₁).2 (Finset.singleton_subset_iff.mpr (e5.symm k₂).2))
                hI_S2
            have hsum_u : ∑ idx ∈ ({i₁, i₂} : Finset (Fin 7)) ∪ I, a idx = s + t_elt := by
              rw [Finset.sum_union hdisj, Finset.sum_pair hi12, add_comm]
            refine mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr
              ⟨{i₁, i₂} ∪ I, hsub_u, hI_ne.mono Finset.subset_union_right, hsum_u⟩, ?_⟩
            rw [map_add, hs_π, ht_π, add_zero]
          have hne : s ≠ s + t_elt := fun h => ht_nz (by simpa using h.symm)
          have hsub : ({s, s + t_elt} : Finset _) ⊆ B_fib x := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          calc 2 = ({s, s + t_elt} : Finset _).card := (Finset.card_pair hne).symm
            _ ≤ (B_fib x).card := Finset.card_le_card hsub
        rw [hsum_A, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
        have h0_3 : 3 ≤ (A_fib 0).card := hA_ge3 0
        have hsum_nz : 4 * 4 ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card := by
          calc 4 * 4 = ∑ _j ∈ Finset.univ.erase (0 : ZMod 5), 4 := by simp
            _ ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card :=
                Finset.sum_le_sum fun j hj => hA_ge4 j (hB_ge2_nz j (Finset.ne_of_mem_erase hj))
        omega

end ZMod5Sq

/-! ### Section 6: Coset Lemmas, Theorem B, Theorem 1.1, Theorem 1.2, and Main H3 -/

section MainTheorems

/-- Helper 6.1: If a i ∉ ⟨a ∘ i.succAbove⟩, then |Σ(a)| ≥ 2|Σ(a')| + 1 -/
lemma card_subseqSums_ge_of_notMem_closure {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin (k + 1) → G) (i : Fin (k + 1)) (h0 : 0 ∉ subseqSums a)
    (hnot : a i ∉ AddSubgroup.closure (Set.range (a ∘ i.succAbove))) :
    2 * (subseqSums (a ∘ i.succAbove)).card + 1 ≤ (subseqSums a).card := by
  let a' := a ∘ i.succAbove
  let H' := AddSubgroup.closure (Set.range a')
  have hsub1 : subseqSums a' ⊆ subseqSums a := by
    intro x hx
    rcases (mem_subseqSums_iff a' x).mp hx with ⟨I, hne, rfl⟩
    refine (mem_subseqSums_iff a _).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
    rfl
  have hsub2 : a i +ᵥ insert 0 (subseqSums a') ⊆ subseqSums a := by
    intro x hx
    rcases Finset.mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
    rcases mem_insert.mp hy with rfl | hy'
    · refine (mem_subseqSums_iff a _).mpr ⟨{i}, ⟨i, by simp⟩, by simp [vadd_eq_add]⟩
    · rcases (mem_subseqSums_iff a' y).mp hy' with ⟨I, _, rfl⟩
      have hi_not : i ∉ I.image i.succAbove := by
        simp only [mem_image, not_exists, not_and]
        intro j _; exact i.succAbove_ne j
      refine (mem_subseqSums_iff a _).mpr
        ⟨insert i (I.image i.succAbove), Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.sum_insert hi_not, Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
      rfl
  have hmemH' : ∀ x ∈ insert 0 (subseqSums a'), x ∈ H' := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact H'.zero_mem
    · rcases (mem_subseqSums_iff a' x).mp hx' with ⟨I, _, rfl⟩
      exact H'.sum_mem fun j _ => AddSubgroup.subset_closure ⟨j, rfl⟩
  have hdisj : Disjoint (subseqSums a') (a i +ᵥ insert 0 (subseqSums a')) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_vadd_finset.mp hx2 with ⟨y, hy, hxy⟩
    have hxH : x ∈ H' := hmemH' x (mem_insert_of_mem hx1)
    have hyH : y ∈ H' := hmemH' y hy
    have hai : a i = x - y := by rw [← hxy]; simp [vadd_eq_add]
    exact hnot (hai ▸ H'.sub_mem hxH hyH)
  have h0' : 0 ∉ subseqSums a' := fun h => h0 (hsub1 h)
  calc 2 * (subseqSums a').card + 1
      = (subseqSums a').card + ((subseqSums a').card + 1) := by omega
    _ = (subseqSums a').card + (a i +ᵥ insert 0 (subseqSums a')).card := by
        rw [Finset.card_vadd_finset, Finset.card_insert_of_notMem h0']
    _ = (subseqSums a' ∪ (a i +ᵥ insert 0 (subseqSums a'))).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (subseqSums a).card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)

/-- Helper 6.2: Quotient by an element of order 2 -/
lemma order_two_quotient_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {k : ℕ}
    (a : Fin (k + 1) → G) (i : Fin (k + 1)) (h0 : 0 ∉ subseqSums a)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) (hord : addOrderOf (a i) = 2)
    [DecidableEq (G ⧸ AddSubgroup.zmultiples (a i))]
    [Fintype (G ⧸ AddSubgroup.zmultiples (a i))] :
    let K := AddSubgroup.zmultiples (a i)
    let a_bar : Fin k → G ⧸ K := QuotientAddGroup.mk' K ∘ a ∘ i.succAbove
    0 ∉ subseqSums a_bar ∧ AddSubgroup.closure (Set.range a_bar) = ⊤ ∧
      2 * (subseqSums a_bar).card + 1 ≤ (subseqSums a).card := by
  classical
  let K := AddSubgroup.zmultiples (a i)
  let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
  let a' := a ∘ i.succAbove
  let a_bar : Fin k → G ⧸ K := π ∘ a'
  have hai_nz : a i ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hord; omega
  have h2ai : a i + a i = 0 := by
    have h := addOrderOf_nsmul_eq_zero (a i)
    rw [hord, two_nsmul] at h
    exact h
  have hK_elems : ∀ x ∈ K, x = 0 ∨ x = a i := by
    intro x hx
    rcases hx with ⟨m, rfl⟩
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hdiv : m = 2 * (m / 2) + m % 2 := by omega
    have h2m : (2 * (m / 2)) • a i = 0 := by
      rw [mul_comm, mul_zsmul, two_zsmul, h2ai, smul_zero]
    change m • a i = 0 ∨ m • a i = a i
    rw [hdiv, add_zsmul, h2m, zero_add]
    rcases hm with h | h <;> rw [h]
    · left; simp
    · right; simp
  have h0_bar : 0 ∉ subseqSums a_bar := by
    intro hmem
    rcases (mem_subseqSums_iff a_bar 0).mp hmem with ⟨I, hne, hsum⟩
    have hπ : π (∑ j ∈ I, a' j) = 0 := by simpa [a_bar, map_sum] using hsum
    have hmemK : (∑ j ∈ I, a' j) ∈ K := (QuotientAddGroup.eq_zero_iff _).mp hπ
    have hi_not : i ∉ I.image i.succAbove := by
      simp only [mem_image, not_exists, not_and]
      intro j _; exact i.succAbove_ne j
    rcases hK_elems _ hmemK with hzero | heq
    · apply h0
      refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
      rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
      exact hzero
    · apply h0
      refine (mem_subseqSums_iff a 0).mpr ⟨insert i (I.image i.succAbove), Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.sum_insert hi_not, Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
      change a i + ∑ j ∈ I, a' j = 0
      rw [heq, h2ai]
  have hgen_bar : AddSubgroup.closure (Set.range a_bar) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
    have hmap : (AddSubgroup.closure (Set.range a)).map π ≤ AddSubgroup.closure (Set.range a_bar) := by
      rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hji : j = i
      · subst hji
        have : π (a j) = 0 := (QuotientAddGroup.eq_zero_iff (a j)).mpr (AddSubgroup.mem_zmultiples (a j))
        rw [this]; exact AddSubgroup.zero_mem _
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
        exact AddSubgroup.subset_closure ⟨m, rfl⟩
    exact hmap ⟨x, hx, rfl⟩
  have hcard : 2 * (subseqSums a_bar).card + 1 ≤ (subseqSums a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => π x) (t := Finset.univ) (fun _ _ => mem_univ _)]
    have hsub : insert 0 (subseqSums a_bar) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset
      (f := fun c : G ⧸ K => ((subseqSums a).filter fun x => π x = c).card) hsub
    rw [Finset.sum_insert h0_bar] at hsum_le
    have h0_ge1 : 1 ≤ ((subseqSums a).filter fun x => π x = 0).card := by
      apply Finset.card_pos.mpr
      refine ⟨a i, mem_filter.mpr ⟨(mem_subseqSums_iff a _).mpr ⟨{i}, ⟨i, by simp⟩, by simp⟩, ?_⟩⟩
      exact (QuotientAddGroup.eq_zero_iff (a i)).mpr (AddSubgroup.mem_zmultiples (a i))
    have hnz_ge2 : ∀ c ∈ subseqSums a_bar, 2 ≤ ((subseqSums a).filter fun x => π x = c).card := by
      intro c hc
      rcases (mem_subseqSums_iff a_bar c).mp hc with ⟨I, hne, hsum⟩
      let x := ∑ j ∈ I, a' j
      have hi_not : i ∉ I.image i.succAbove := by
        simp only [mem_image, not_exists, not_and]
        intro j _; exact i.succAbove_ne j
      have hx_mem : x ∈ subseqSums a := by
        refine (mem_subseqSums_iff a x).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
        rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
        rfl
      have hxai_mem : x + a i ∈ subseqSums a := by
        refine (mem_subseqSums_iff a (x + a i)).mpr
          ⟨insert i (I.image i.succAbove), Finset.insert_nonempty _ _, ?_⟩
        rw [Finset.sum_insert hi_not, Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h),
          add_comm]
        rfl
      have hxπ : π x = c := by simpa [x, a_bar, map_sum] using hsum
      have hπai : π (a i) = 0 :=
        (QuotientAddGroup.eq_zero_iff (a i)).mpr (AddSubgroup.mem_zmultiples (a i))
      have hxaiπ : π (x + a i) = c := by
        rw [map_add, hxπ, hπai, add_zero]
      have hne_pair : x ≠ x + a i := fun h => hai_nz (by simpa using h.symm)
      have hpair_sub : ({x, x + a i} : Finset G) ⊆ (subseqSums a).filter fun z => π z = c := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨hx_mem, hxπ⟩
        · exact mem_filter.mpr ⟨hxai_mem, hxaiπ⟩
      calc 2 = ({x, x + a i} : Finset G).card := (Finset.card_pair hne_pair).symm
        _ ≤ ((subseqSums a).filter fun z => π z = c).card := Finset.card_le_card hpair_sub
    have hsum_bar : (subseqSums a_bar).card * 2 ≤
        ∑ c ∈ subseqSums a_bar, ((subseqSums a).filter fun x => π x = c).card := by
      calc (subseqSums a_bar).card * 2 = ∑ _c ∈ subseqSums a_bar, 2 := by simp
        _ ≤ _ := Finset.sum_le_sum hnz_ge2
    omega
  exact ⟨h0_bar, hgen_bar, hcard⟩

/-- Helper 6.3: Coset lower bound when partitioning indices into S_in (in K) and S_out (outside K) -/
lemma card_subseqSums_ge_of_coset_split {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (a : Fin k → G) (h0 : 0 ∉ subseqSums a)
    (K : AddSubgroup G) [DecidablePred (· ∈ K)] [DecidableEq (G ⧸ K)] [Fintype (G ⧸ K)] :
    let S_in := Finset.univ.filter fun i : Fin k => a i ∈ K
    let S_out := Finset.univ.filter fun i : Fin k => a i ∉ K
    let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
    let R : Finset (G ⧸ K) := insert 0 (subseqSumsOn S_out (π ∘ a))
    S_in.card + (R.card - 1) * (S_in.card + 1) ≤ (subseqSums a).card := by
  classical
  let S_in := Finset.univ.filter fun i : Fin k => a i ∈ K
  let S_out := Finset.univ.filter fun i : Fin k => a i ∉ K
  let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
  let R : Finset (G ⧸ K) := insert 0 (subseqSumsOn S_out (π ∘ a))
  have h0_in : 0 ∉ subseqSumsOn S_in a := fun h => h0 (subseqSumsOn_mono (Finset.subset_univ S_in) a h)
  have hin_ge : S_in.card ≤ (subseqSumsOn S_in a).card := card_subseqSumsOn_ge_card S_in a h0_in
  have hfib0 : S_in.card ≤ ((subseqSums a).filter fun x => π x = 0).card := by
    refine hin_ge.trans (Finset.card_le_card ?_)
    intro x hx
    refine mem_filter.mpr ⟨subseqSumsOn_mono (Finset.subset_univ S_in) a hx, ?_⟩
    rcases (mem_subseqSumsOn_iff _ _ _).mp hx with ⟨I, hIS, _, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr (K.sum_mem fun i hi => (mem_filter.mp (hIS hi)).2)
  have hfib_nz : ∀ c ∈ R.erase 0, S_in.card + 1 ≤ ((subseqSums a).filter fun x => π x = c).card := by
    intro c hc
    have hcnz : c ≠ 0 := Finset.ne_of_mem_erase hc
    have hc_mem : c ∈ subseqSumsOn S_out (π ∘ a) :=
      (mem_insert.mp (Finset.mem_of_mem_erase hc)).resolve_left hcnz
    rcases (mem_subseqSumsOn_iff _ _ _).mp hc_mem with ⟨J, hJ_out, hJ_ne, hJ_sum⟩
    let sJ := ∑ j ∈ J, a j
    have hsJ_π : π sJ = c := by simpa [sJ, map_sum] using hJ_sum
    have hsub : sJ +ᵥ insert 0 (subseqSumsOn S_in a) ⊆ (subseqSums a).filter fun x => π x = c := by
      intro x hx
      rcases Finset.mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
      rcases mem_insert.mp hy with rfl | hy'
      · refine mem_filter.mpr ⟨?_, by simp [vadd_eq_add, hsJ_π]⟩
        exact (mem_subseqSums_iff a _).mpr ⟨J, hJ_ne, by simp [sJ, vadd_eq_add]⟩
      · rcases (mem_subseqSumsOn_iff _ _ _).mp hy' with ⟨I, hI_in, _, rfl⟩
        have hdisj : Disjoint J I := by
          rw [Finset.disjoint_left]; intro idx hJidx hIidx
          exact (mem_filter.mp (hJ_out hJidx)).2 (mem_filter.mp (hI_in hIidx)).2
        have hπI : π (∑ i ∈ I, a i) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr (K.sum_mem fun i hi => (mem_filter.mp (hI_in hi)).2)
        refine mem_filter.mpr ⟨?_, by simp [vadd_eq_add, map_add, hsJ_π, hπI]⟩
        refine (mem_subseqSums_iff a _).mpr ⟨J ∪ I, hJ_ne.mono Finset.subset_union_left, ?_⟩
        rw [Finset.sum_union hdisj]; rfl
    calc S_in.card + 1 ≤ (subseqSumsOn S_in a).card + 1 := Nat.add_le_add_right hin_ge 1
      _ = (sJ +ᵥ insert 0 (subseqSumsOn S_in a)).card := by
          rw [Finset.card_vadd_finset, Finset.card_insert_of_notMem h0_in]
      _ ≤ ((subseqSums a).filter fun x => π x = c).card := Finset.card_le_card hsub
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => π x) (t := Finset.univ) (fun _ _ => mem_univ _)]
  have hsum_le := Finset.sum_le_sum_of_subset
    (f := fun c : G ⧸ K => ((subseqSums a).filter fun x => π x = c).card) (Finset.subset_univ R)
  have h0R : (0 : G ⧸ K) ∈ R := mem_insert_self _ _
  rw [← Finset.add_sum_erase _ _ h0R] at hsum_le
  have hsum_nz : (R.erase 0).card * (S_in.card + 1) ≤
      ∑ c ∈ R.erase 0, ((subseqSums a).filter fun x => π x = c).card := by
    calc (R.erase 0).card * (S_in.card + 1) = ∑ _c ∈ R.erase 0, (S_in.card + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum hfib_nz
  rw [Finset.card_erase_of_mem h0R] at hsum_nz
  change S_in.card + (R.card - 1) * (S_in.card + 1) ≤ ∑ c : G ⧸ K, ((subseqSums a).filter fun x => π x = c).card
  omega

/-- Helper 6.4: 2 nonzero generators of a group Q with |Q| >= 3 give >= 3 subset sums -/
lemma coset_sum_two_ge_three {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (hQ : 3 ≤ Fintype.card Q) (x y : Q) (hx : x ≠ 0) (hy : y ≠ 0)
    (hgen : AddSubgroup.closure ({x, y} : Set Q) = ⊤) :
    3 ≤ ({0, x, y, x + y} : Finset Q).card := by
  let R : Finset Q := {0, x, y, x + y}
  by_contra hlt
  have hsub2 : ({0, x} : Finset Q) ⊆ R := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [R]
  have hcard2 : ({0, x} : Finset Q).card = 2 := Finset.card_pair hx.symm
  have hReq : R = {0, x} := Finset.eq_of_subset_of_card_le hsub2 (by change ¬ 3 ≤ R.card at hlt; omega) |>.symm
  have hy_mem : y ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
  have hyx : y = x := by
    simp only [mem_insert, mem_singleton] at hy_mem
    exact hy_mem.resolve_left hy
  have hxy_mem : x + y ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
  rw [hyx] at hxy_mem
  have h2x : x + x = 0 := by
    simp only [mem_insert, mem_singleton] at hxy_mem
    rcases hxy_mem with h | h
    · exact h
    · exact absurd (by simpa using h) hx
  -- Every element of Q lies in {0, x}
  let H : AddSubgroup Q :=
    { carrier := ({0, x} : Set Q)
      zero_mem' := by simp
      add_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h2x]
      neg_mem' := by
        rintro a (rfl | rfl)
        · simp
        · right; exact neg_eq_iff_add_eq_zero.mpr h2x }
  have htop : (⊤ : AddSubgroup Q) ≤ H := by
    rw [← hgen]
    exact (AddSubgroup.closure_le H).mpr (by intro z hz; rcases hz with rfl | rfl <;> simp [H, hyx])
  have huniv : (Finset.univ : Finset Q) ⊆ {0, x} := by
    intro q _
    have hq : q ∈ H := htop trivial
    rcases hq with rfl | rfl <;> simp
  have hle2 : Fintype.card Q ≤ 2 := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card huniv).trans hcard2.le
  omega

/-- Helper 6.5: 3 nonzero generators of a group Q with |Q| >= 4 give >= 4 subset sums -/
lemma coset_sum_three_ge_four {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (hQ : 4 ≤ Fintype.card Q) (x y z : Q) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hgen : AddSubgroup.closure ({x, y, z} : Set Q) = ⊤) :
    4 ≤ ({0, x, y, z, x + y, x + z, y + z, x + y + z} : Finset Q).card := by
  let R : Finset Q := {0, x, y, z, x + y, x + z, y + z, x + y + z}
  -- Helper: if some u has 2u = 0 and {x,y,z} ⊆ {0, u}, contradiction with |Q| >= 4
  have hord2_contra : ∀ u : Q, u + u = 0 →
      (x = 0 ∨ x = u) → (y = 0 ∨ y = u) → (z = 0 ∨ z = u) → False := by
    intro u h2u hx' hy' hz'
    let H : AddSubgroup Q :=
      { carrier := ({0, u} : Set Q)
        zero_mem' := by simp
        add_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h2u]
        neg_mem' := by
          rintro a (rfl | rfl)
          · simp
          · right; exact neg_eq_iff_add_eq_zero.mpr h2u }
    have htop : (⊤ : AddSubgroup Q) ≤ H := by
      rw [← hgen]
      exact (AddSubgroup.closure_le H).mpr (by
        intro w hw; rcases hw with rfl | rfl | rfl <;> assumption)
    have huniv : (Finset.univ : Finset Q) ⊆ {0, u} := by
      intro q _
      have hq : q ∈ H := htop trivial
      rcases hq with rfl | rfl <;> simp
    have hle2 : Fintype.card Q ≤ 2 := by
      rw [← Finset.card_univ]
      exact (Finset.card_le_card huniv).trans (Finset.card_le_two)
    omega
  -- Helper: if some u has 3u = 0 and {x,y,z} ⊆ {0, u, u+u}, contradiction with |Q| >= 4
  have hord3_contra : ∀ u : Q, u + u + u = 0 →
      (x = 0 ∨ x = u ∨ x = u + u) → (y = 0 ∨ y = u ∨ y = u + u) → (z = 0 ∨ z = u ∨ z = u + u) →
      False := by
    intro u h3u hx' hy' hz'
    let H : AddSubgroup Q :=
      { carrier := ({0, u, u + u} : Set Q)
        zero_mem' := by simp
        add_mem' := by
          rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl)
          · simp
          · simp
          · simp
          · simp
          · simp
          · left; rw [← add_assoc]; exact h3u
          · simp
          · left; exact h3u
          · right; left; calc (u + u) + (u + u) = (u + u + u) + u := by abel
              _ = u := by rw [h3u, zero_add]
        neg_mem' := by
          rintro a (rfl | rfl | rfl)
          · simp
          · right; right; exact neg_eq_iff_add_eq_zero.mpr (by rw [← add_assoc]; exact h3u)
          · right; left; exact neg_eq_iff_add_eq_zero.mpr h3u }
    have htop : (⊤ : AddSubgroup Q) ≤ H := by
      rw [← hgen]
      exact (AddSubgroup.closure_le H).mpr (by
        intro w hw; rcases hw with rfl | rfl | rfl <;> assumption)
    have huniv : (Finset.univ : Finset Q) ⊆ {0, u, u + u} := by
      intro q _
      have hq : q ∈ H := htop trivial
      rcases hq with rfl | rfl | rfl <;> simp
    have hle3 : Fintype.card Q ≤ 3 := by
      rw [← Finset.card_univ]
      exact (Finset.card_le_card huniv).trans (Finset.card_le_three)
    omega
  by_contra hlt
  change ¬ 4 ≤ R.card at hlt
  have h0x : ({0, x} : Finset Q) ⊆ R := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [R]
  have hR_ge2 : 2 ≤ R.card := by
    calc 2 = ({0, x} : Finset Q).card := (Finset.card_pair hx.symm).symm
      _ ≤ R.card := Finset.card_le_card h0x
  have hR_cases : R.card = 2 ∨ R.card = 3 := by omega
  rcases hR_cases with hR2 | hR3
  · have hReq : R = {0, x} :=
      (Finset.eq_of_subset_of_card_le h0x (by rw [hR2, Finset.card_pair hx.symm])).symm
    have hyx : y = x := by
      have : y ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
      exact (by simpa using this : y = 0 ∨ y = x).resolve_left hy
    have hzx : z = x := by
      have : z ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
      exact (by simpa using this : z = 0 ∨ z = x).resolve_left hz
    have h2x : x + x = 0 := by
      have : x + y ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
      rw [hyx] at this
      rcases (by simpa using this : x + x = 0 ∨ x + x = x) with h | h
      · exact h
      · exact absurd (by simpa using h) hx
    exact hord2_contra x h2x (Or.inr rfl) (Or.inr hyx) (Or.inr hzx)
  · -- R.card = 3: R = {0, u, v} with 0, u, v pairwise distinct
    have h0R : (0 : Q) ∈ R := by simp [R]
    have herase2 : (R.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0R, hR3]
    obtain ⟨u, v, huv, herase_eq⟩ := Finset.card_eq_two.mp herase2
    have hReq : R = {0, u, v} := by
      rw [← Finset.insert_erase h0R, herase_eq]
    have hu0 : u ≠ 0 := by
      have : u ∈ R.erase 0 := herase_eq ▸ by simp
      exact Finset.ne_of_mem_erase this
    have hv0 : v ≠ 0 := by
      have : v ∈ R.erase 0 := herase_eq ▸ by simp
      exact Finset.ne_of_mem_erase this
    have hmem_uv : ∀ w : Q, w ∈ R → w ≠ 0 → w = u ∨ w = v := by
      intro w hw hw0
      rw [hReq] at hw
      simp only [mem_insert, mem_singleton] at hw
      exact hw.resolve_left hw0
    -- Helper: when two of x,y,z equal a and the third equals b (with R = {0, a, b}), contradiction!
    have hpair : ∀ a b : Q, a ≠ 0 → b ≠ 0 → a ≠ b → R = {0, a, b} →
        a + a ∈ R → a + b ∈ R →
        (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → False := by
      intro a b ha0 hb0 hab hRab h2a hab_mem hx' hy' hz'
      have h2a_mem : a + a = 0 ∨ a + a = a ∨ a + a = b := by
        rw [hRab] at h2a; simpa using h2a
      rcases h2a_mem with h2a0 | h2aa | h2ab
      · rw [hRab] at hab_mem
        rcases (by simpa using hab_mem : a + b = 0 ∨ a + b = a ∨ a + b = b) with h1 | h2 | h3
        · have hba : b = a := by
            calc b = (a + a) + b := by rw [h2a0, zero_add]
              _ = a + (a + b) := add_assoc _ _ _
              _ = a := by rw [h1, add_zero]
          exact hab hba.symm
        · exact hb0 (by simpa using h2)
        · exact ha0 (by simpa using h3)
      · exact ha0 (by simpa using h2aa)
      · have h3a : a + a + a = 0 := by
          rw [hRab, ← h2ab] at hab_mem
          have hdisj : a + (a + a) = 0 ∨ a + a = 0 ∨ a = 0 := by simpa using hab_mem
          rcases hdisj with h1 | h2 | h3
          · rw [add_assoc]; exact h1
          · exact absurd (h2ab ▸ h2) hb0
          · exact absurd h3 ha0
        exact hord3_contra a h3a
          (by rcases hx' with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (h.trans h2ab.symm)))
          (by rcases hy' with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (h.trans h2ab.symm)))
          (by rcases hz' with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (h.trans h2ab.symm)))
    have hxuv : x = u ∨ x = v := hmem_uv x (by simp [R]) hx
    have hyuv : y = u ∨ y = v := hmem_uv y (by simp [R]) hy
    have hzuv : z = u ∨ z = v := hmem_uv z (by simp [R]) hz
    have hRvu : R = {0, v, u} := by
      rw [hReq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
    have hcase_eq : ∀ a b : Q, a ≠ 0 → b ≠ 0 → a ≠ b → R = {0, a, b} →
        x = a → y = a → z = a → False := by
      intro a b ha0 hb0 hab hRab hx' hy' hz'
      have h2a : a + a ∈ R := by
        have h : x + y ∈ R := by simp [R]
        rwa [hx', hy'] at h
      rw [hRab] at h2a
      rcases (by simpa using h2a : a + a = 0 ∨ a + a = a ∨ a + a = b) with h1 | h2 | h3
      · exact hord2_contra a h1 (Or.inr hx') (Or.inr hy') (Or.inr hz')
      · exact ha0 (by simpa using h2)
      · have h3a : a + a + a ∈ R := by
          have h : x + y + z ∈ R := by simp [R]
          rwa [hx', hy', hz'] at h
        rw [hRab, ← h3] at h3a
        have hdisj : a + a + a = 0 ∨ a + a = 0 ∨ a = 0 := by simpa [add_assoc] using h3a
        rcases hdisj with k1 | k2 | k3
        · exact hord3_contra a k1 (Or.inr (Or.inl hx')) (Or.inr (Or.inl hy')) (Or.inr (Or.inl hz'))
        · exact hb0 (h3 ▸ k2)
        · exact ha0 k3
    rcases hxuv with hx1 | hx2 <;> rcases hyuv with hy1 | hy2 <;> rcases hzuv with hz1 | hz2
    · exact hcase_eq u v hu0 hv0 huv hReq hx1 hy1 hz1
    · exact hpair u v hu0 hv0 huv hReq
        (by have h : x + y ∈ R := by simp [R]
            rwa [hx1, hy1] at h)
        (by have h : x + z ∈ R := by simp [R]
            rwa [hx1, hz2] at h)
        (Or.inl hx1) (Or.inl hy1) (Or.inr hz2)
    · exact hpair u v hu0 hv0 huv hReq
        (by have h : x + z ∈ R := by simp [R]
            rwa [hx1, hz1] at h)
        (by have h : x + y ∈ R := by simp [R]
            rwa [hx1, hy2] at h)
        (Or.inl hx1) (Or.inr hy2) (Or.inl hz1)
    · exact hpair v u hv0 hu0 huv.symm hRvu
        (by have h : y + z ∈ R := by simp [R]
            rwa [hy2, hz2] at h)
        (by have h : x + y ∈ R := by simp [R]
            rw [hx1, hy2, add_comm] at h; exact h)
        (Or.inr hx1) (Or.inl hy2) (Or.inl hz2)
    · exact hpair u v hu0 hv0 huv hReq
        (by have h : y + z ∈ R := by simp [R]
            rwa [hy1, hz1] at h)
        (by have h : x + y ∈ R := by simp [R]
            rw [hx2, hy1, add_comm] at h; exact h)
        (Or.inr hx2) (Or.inl hy1) (Or.inl hz1)
    · exact hpair v u hv0 hu0 huv.symm hRvu
        (by have h : x + z ∈ R := by simp [R]
            rwa [hx2, hz2] at h)
        (by have h : x + y ∈ R := by simp [R]
            rwa [hx2, hy1] at h)
        (Or.inl hx2) (Or.inr hy1) (Or.inl hz2)
    · exact hpair v u hv0 hu0 huv.symm hRvu
        (by have h : x + y ∈ R := by simp [R]
            rwa [hx2, hy2] at h)
        (by have h : x + z ∈ R := by simp [R]
            rwa [hx2, hz1] at h)
        (Or.inl hx2) (Or.inl hy2) (Or.inr hz1)
    · exact hcase_eq v u hv0 hu0 huv.symm hRvu hx2 hy2 hz2

def Bad1 {G : Type*} [AddCommGroup G] {k : ℕ} (a : Fin k → G) : Prop :=
  ∃ K : AddSubgroup G, IsAddCyclic K ∧ Nat.card {i : Fin k // a i ∉ K} ≤ 1

def Bad2 {G : Type*} [AddCommGroup G] {k : ℕ} (a : Fin k → G) : Prop :=
  ∃ K : AddSubgroup G, IsAddCyclic K ∧ Nat.card {i : Fin k // a i ∉ K} ≤ 2

private lemma isAddCyclic_zmultiples_aux {G : Type*} [AddCommGroup G] (g : G) :
    IsAddCyclic (AddSubgroup.zmultiples g) := by
  refine ⟨⟨g, AddSubgroup.mem_zmultiples g⟩, ?_⟩
  rintro ⟨_, ⟨m, rfl⟩⟩
  exact ⟨m, Subtype.ext rfl⟩

private lemma addOrderOf_ge_two {G : Type*} [AddCommGroup G] [Fintype G] {g : G} (hg : g ≠ 0) :
    2 ≤ addOrderOf g := by
  have hpos : 0 < addOrderOf g := by
    rw [← Nat.card_zmultiples]
    exact Nat.card_pos
  have hne1 : addOrderOf g ≠ 1 := by
    intro h1
    have h0 := addOrderOf_nsmul_eq_zero g
    rw [h1, one_nsmul] at h0
    exact hg h0
  omega

private lemma isAddCyclic_of_coExp_eq_one {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (h1 : coExp G = 1) : IsAddCyclic G := by
  obtain ⟨_, _, _, _, ⟨eqv⟩⟩ := rankLeTwo_params hG
  rw [h1] at eqv
  have hcyc1 : IsAddCyclic (ZMod 1 × ZMod (AddMonoid.exponent G)) := by
    refine ⟨(0, 1), ?_⟩
    rintro ⟨x, y⟩; refine ⟨y.val, ?_⟩
    ext
    · exact Subsingleton.elim _ _
    · simp
  obtain ⟨g₀, hg₀⟩ := hcyc1
  refine ⟨eqv.symm g₀, fun y => ?_⟩
  obtain ⟨m, hm⟩ := hg₀ (eqv y)
  refine ⟨m, ?_⟩
  dsimp only at hm ⊢
  rw [← map_zsmul, hm, eqv.symm_apply_apply]

private lemma closure_range_restrict {G : Type*} [AddCommGroup G] {k : ℕ} (a : Fin k → G) :
    let H := AddSubgroup.closure (Set.range a)
    let aH : Fin k → H := fun j => ⟨a j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
    AddSubgroup.closure (Set.range aH) = ⊤ := by
  intro H aH
  rw [eq_top_iff]; rintro ⟨x, hx⟩ _
  have hmap : (AddSubgroup.closure (Set.range aH)).map H.subtype = H := by
    rw [AddMonoidHom.map_closure]; congr 1; ext z; simp [aH]
  rw [← hmap] at hx
  rcases hx with ⟨w, hw, hwx⟩
  have heq : w = ⟨x, hx⟩ := Subtype.ext hwx
  exact heq ▸ hw

/-- Theorem B (Olson-White / Yuan): Any zero-free generating sequence of length k >= 2 in a
    non-cyclic rank-2 finite abelian group has >= 2k - 1 nonempty subsequence sums. -/
theorem theorem_B : ∀ k : ℕ, 2 ≤ k →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      HasRankLeTwo G → 2 ≤ coExp G →
      ∀ (a : Fin k → G), 0 ∉ subseqSums a → AddSubgroup.closure (Set.range a) = ⊤ →
        2 * k - 1 ≤ (subseqSums a).card := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk G _ _ _ hG hco a h0 hgen
    classical
    by_cases hk1 : k = 1
    · subst hk1
      have hne0 : a 0 ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{0}, ⟨0, by simp⟩, by simpa using h⟩)
      have hne1 : a 1 ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{1}, ⟨1, by simp⟩, by simpa using h⟩)
      have h01 : a 0 ≠ a 1 := by
        intro heq
        have hcyc : IsAddCyclic (⊤ : AddSubgroup G) := by
          refine ⟨⟨a 0, trivial⟩, ?_⟩
          rintro ⟨x, _⟩
          have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
          have hsub : AddSubgroup.closure (Set.range a) ≤ AddSubgroup.zmultiples (a 0) := by
            rw [AddSubgroup.closure_le]
            rintro _ ⟨j, rfl⟩
            fin_cases j
            · exact AddSubgroup.mem_zmultiples (a 0)
            · change a 1 ∈ AddSubgroup.zmultiples (a 0)
              rw [← heq]; exact AddSubgroup.mem_zmultiples (a 0)
          rcases hsub hx with ⟨m, hm⟩
          exact ⟨m, Subtype.ext hm⟩
        have hle := coExp_le_card_quotient_of_cyclic hG (⊤ : AddSubgroup G) hcyc
        have hsub_q : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) := ⟨fun x y => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
          exact QuotientAddGroup.eq.mpr trivial⟩
        have hq1 : Fintype.card (G ⧸ (⊤ : AddSubgroup G)) ≤ 1 :=
          Fintype.card_le_one_iff_subsingleton.mpr hsub_q
        omega
      have h0_01 : a 0 ≠ a 0 + a 1 := fun h => hne1 (by simpa using h.symm)
      have h1_01 : a 1 ≠ a 0 + a 1 := fun h => hne0 (by
        have := congrArg (· - a 1) h; simpa using this.symm)
      have hsub : ({a 0, a 1, a 0 + a 1} : Finset G) ⊆ subseqSums a := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (mem_subseqSums_iff a _).mpr ⟨{0}, ⟨0, by simp⟩, by simp⟩
        · exact (mem_subseqSums_iff a _).mpr ⟨{1}, ⟨1, by simp⟩, by simp⟩
        · exact (mem_subseqSums_iff a _).mpr
            ⟨{0, 1}, ⟨0, by simp⟩, by rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]⟩
      calc 2 * (1 + 1) - 1 = 3 := by decide
        _ = ({a 0, a 1, a 0 + a 1} : Finset G).card := by
            rw [Finset.card_insert_of_notMem (by simp [h01, h0_01]),
                Finset.card_insert_of_notMem (by simp [h1_01]), Finset.card_singleton]
        _ ≤ (subseqSums a).card := Finset.card_le_card hsub
    · have hk2 : 2 ≤ k := by omega
      by_cases hex_cyc : ∃ i : Fin (k + 1),
          coExp (AddSubgroup.closure (Set.range (a ∘ i.succAbove))) < 2
      · rcases hex_cyc with ⟨i, hi_lt⟩
        let H' := AddSubgroup.closure (Set.range (a ∘ i.succAbove))
        change coExp H' < 2 at hi_lt
        have hnot : a i ∉ H' := by
          intro hmem
          have htop : H' = ⊤ := by
            rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
            rintro _ ⟨j, rfl⟩
            by_cases hji : j = i
            · exact hji ▸ hmem
            · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
              exact AddSubgroup.subset_closure ⟨m, rfl⟩
          have heqv : H' ≃+ G := (AddEquiv.subsemigroupCongr (by rw [htop])).trans AddSubgroup.topEquiv
          have hco_eq : coExp H' = coExp G := by
            simp only [coExp, Fintype.card_congr heqv.toEquiv, addEquiv_exponent_eq heqv]
          omega
        have h1 := card_subseqSums_ge_of_notMem_closure a i h0 hnot
        have h0' : 0 ∉ subseqSums (a ∘ i.succAbove) := by
          intro hm; apply h0
          rcases (mem_subseqSums_iff _ 0).mp hm with ⟨I, hne, hsum⟩
          refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
          rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
        have h2 := card_subseqSums_ge_length (a ∘ i.succAbove) h0'
        omega
      · push Not at hex_cyc
        by_contra hlt
        let A := subseqSums a
        have hA_le : A.card ≤ 2 * k := by change (subseqSums a).card ≤ 2 * k; omega
        have hdrop : ∀ i : Fin (k + 1), 2 * k - 1 ≤ (subseqSums (a ∘ i.succAbove)).card := by
          intro i
          let a' := a ∘ i.succAbove
          let H' := AddSubgroup.closure (Set.range a')
          let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
          have h0' : 0 ∉ subseqSums a' := by
            intro hm; apply h0
            rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
            refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
            rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
          have h0H : 0 ∉ subseqSums aH := by
            intro hm; apply h0'
            have := subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)
            rw [← this]; exact mem_image.mpr ⟨0, hm, rfl⟩
          have hIH := ih hk2 H' (hasRankLeTwo_subgroup hG H') (hex_cyc i) aH h0H (closure_range_restrict a')
          have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
            rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                Finset.card_image_of_injective _ Subtype.val_injective]
          change 2 * k - 1 ≤ (subseqSums a').card
          omega
        let X : Finset G := Finset.univ.image a
        have hX0 : (0 : G) ∉ X := by
          intro hmem
          rcases mem_image.mp hmem with ⟨i, _, hi⟩
          exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using hi⟩)
        have hXgen : AddSubgroup.closure (X : Set G) = ⊤ := by
          have : (X : Set G) = Set.range a := by ext x; simp [X]
          rw [this]; exact hgen
        have hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 1 := by
          intro x hx
          rcases mem_image.mp hx with ⟨i, _, rfl⟩
          have h1 := card_vadd_sdiff_le_sub_succAbove a i
          have h2 := hdrop i
          change ((a i +ᵥ A) \ A).card ≤ A.card - (subseqSums (a ∘ i.succAbove)).card at h1
          omega
        let Y : Finset G := {a 0}
        let H := AddSubgroup.closure (Y : Set G)
        have hYX : Y ⊆ X := Finset.singleton_subset_iff.mpr (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
        have hH_eq : H = AddSubgroup.zmultiples (a 0) := by
          simp [H, Y, AddSubgroup.zmultiples_eq_closure]
        have hH_cyc : IsAddCyclic H := by
          rw [hH_eq]; exact isAddCyclic_zmultiples_aux (a 0)
        have hH_card : 2 ≤ Fintype.card H := by
          have ha0 : a 0 ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{0}, ⟨0, by simp⟩, by simpa using h⟩)
          have hord : 2 ≤ addOrderOf (a 0) := addOrderOf_ge_two ha0
          have hc : Fintype.card H = addOrderOf (a 0) := by
            rw [← Nat.card_eq_fintype_card, hH_eq, Nat.card_zmultiples]
          omega
        have hQ_card : 2 ≤ Fintype.card (G ⧸ H) :=
          hco.trans (coExp_le_card_quotient_of_cyclic hG H hH_cyc)
        have h29 := min_card_le_sq 1 le_rfl X Y A hX0 hXgen hYX hXbd H rfl hH_card hQ_card
        have hA_ge3 : 3 ≤ A.card := by
          have := card_subseqSums_ge_length a h0; change k + 1 ≤ A.card at this; omega
        have hcompl_le1 : (Finset.univ \ A).card ≤ 1 := by
          rcases min_le_iff.mp h29 with h1 | h2 <;> omega
        have hcardG_le : Fintype.card G ≤ A.card + 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
          rw [Finset.card_univ] at this
          omega
        obtain ⟨hd, he, hde, hcardG, _⟩ := rankLeTwo_params hG
        have he_ge2 : 2 ≤ AddMonoid.exponent G := hco.trans (Nat.le_of_dvd (by omega) hde)
        have hdav := davenport_rankLeTwo hG a h0
        have hmul : 2 * coExp G + 2 * AddMonoid.exponent G ≤ coExp G * AddMonoid.exponent G + 4 := by
          nlinarith
        omega

/-- Theorem 1.1 (Yuan 2009): Rank-2 with coExp >= 3, not Bad1 -> |Σ(a)| >= 3k - 4 -/
theorem theorem_1_1 : ∀ k : ℕ, 2 ≤ k →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      HasRankLeTwo G → 3 ≤ coExp G →
      ∀ (a : Fin k → G), 0 ∉ subseqSums a → AddSubgroup.closure (Set.range a) = ⊤ →
        ¬ Bad1 a → 3 * k - 4 ≤ (subseqSums a).card := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk G _ _ _ hG hco a h0 hgen hnotbad
    classical
    by_cases hk2 : k ≤ 2
    · have hB := theorem_B (k + 1) hk G hG (by omega) a h0 hgen
      omega
    · have hk3 : 3 ≤ k := by omega
      by_cases hex2 : ∃ i : Fin (k + 1), addOrderOf (a i) = 2
      · rcases hex2 with ⟨i, hord⟩
        let K := AddSubgroup.zmultiples (a i)
        obtain ⟨h0_bar, hgen_bar, hcard_bar⟩ := order_two_quotient_bound a i h0 hgen hord
        have hco_bar : 2 ≤ coExp (G ⧸ K) := coExp_quot_order_two_ge_two hG hco (a i) hord
        have hB := theorem_B k (by omega) (G ⧸ K) (hasRankLeTwo_quotient hG K) hco_bar
          (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove) h0_bar hgen_bar
        change 2 * (subseqSums (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove)).card + 1 ≤
          (subseqSums a).card at hcard_bar
        omega
      · push Not at hex2
        by_cases hex_small : ∃ i : Fin (k + 1),
            coExp (AddSubgroup.closure (Set.range (a ∘ i.succAbove))) < 3
        · rcases hex_small with ⟨i, hi_lt⟩
          let a' := a ∘ i.succAbove
          let H' := AddSubgroup.closure (Set.range a')
          change coExp H' < 3 at hi_lt
          have hH'_rk := hasRankLeTwo_subgroup hG H'
          obtain ⟨hd', _, _, _, _⟩ := rankLeTwo_params hH'_rk
          by_cases hd1 : coExp H' = 1
          · exfalso; apply hnotbad
            refine ⟨H', isAddCyclic_of_coExp_eq_one hH'_rk hd1, ?_⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            have hsub : (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ H') ⊆ {i} := by
              intro j hj
              have hjn : a j ∉ H' := (mem_filter.mp hj).2
              by_contra hji
              have hji' : j ≠ i := by simpa using hji
              obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji'
              exact hjn (AddSubgroup.subset_closure ⟨m, rfl⟩)
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hco2 : 2 ≤ coExp H' := by omega
            have hnot : a i ∉ H' := by
              intro hmem
              have htop : H' = ⊤ := by
                rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
                rintro _ ⟨j, rfl⟩
                by_cases hji : j = i
                · exact hji ▸ hmem
                · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                  exact AddSubgroup.subset_closure ⟨m, rfl⟩
              have heqv : H' ≃+ G := (AddEquiv.subsemigroupCongr (by rw [htop])).trans AddSubgroup.topEquiv
              have hco_eq : coExp H' = coExp G := by
                simp only [coExp, Fintype.card_congr heqv.toEquiv, addEquiv_exponent_eq heqv]
              omega
            let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
            have h0' : 0 ∉ subseqSums a' := by
              intro hm; apply h0
              rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
              refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
              rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
            have h0H : 0 ∉ subseqSums aH := by
              intro hm; apply h0'
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
              exact mem_image.mpr ⟨0, hm, rfl⟩
            have hB := theorem_B k (by omega) H' hH'_rk hco2 aH h0H (closure_range_restrict a')
            have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                  Finset.card_image_of_injective _ Subtype.val_injective]
            have h1 := card_subseqSums_ge_of_notMem_closure a i h0 hnot
            change 2 * (subseqSums a').card + 1 ≤ (subseqSums a).card at h1
            omega
        · push Not at hex_small
          by_cases hex_bad : ∃ i : Fin (k + 1), Bad1 (a ∘ i.succAbove)
          · rcases hex_bad with ⟨i, K, hK_cyc, hK_le1⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le1
            let S_in := Finset.univ.filter fun j : Fin (k + 1) => a j ∈ K
            let S_out := Finset.univ.filter fun j : Fin (k + 1) => a j ∉ K
            have hSout_ge2 : 2 ≤ S_out.card := by
              by_contra hlt
              apply hnotbad
              refine ⟨K, hK_cyc, ?_⟩
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              change S_out.card ≤ 1; omega
            have hSout_le2 : S_out.card ≤ 2 := by
              have hsub : S_out.erase i ⊆ (Finset.univ.filter fun m : Fin k => a (i.succAbove m) ∉ K).image i.succAbove := by
                intro j hj
                rcases mem_erase.mp hj with ⟨hji, hjout⟩
                obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hjout).2⟩, rfl⟩
              have h1 := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hK_le1
              have h2 := Finset.pred_card_le_card_erase (s := S_out) (a := i)
              omega
            have hSout_eq2 : S_out.card = 2 := by omega
            have hSin_eq : S_in.card = k - 1 := by
              have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
                (p := fun j => a j ∈ K)
              rw [Finset.card_univ, Fintype.card_fin] at hpart
              change S_in.card + S_out.card = k + 1 at hpart
              omega
            obtain ⟨j₁, j₂, hj12, hSout_pair⟩ := Finset.card_eq_two.mp hSout_eq2
            let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
            have hQ_ge3 : 3 ≤ Fintype.card (G ⧸ K) :=
              hco.trans (coExp_le_card_quotient_of_cyclic hG K hK_cyc)
            have hj1_nz : π (a j₁) ≠ 0 := by
              intro hz
              have hj1_out : j₁ ∈ S_out := hSout_pair ▸ by simp
              exact (mem_filter.mp hj1_out).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hj2_nz : π (a j₂) ≠ 0 := by
              intro hz
              have hj2_out : j₂ ∈ S_out := hSout_pair ▸ by simp
              exact (mem_filter.mp hj2_out).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hQ_gen : AddSubgroup.closure ({π (a j₁), π (a j₂)} : Set (G ⧸ K)) = ⊤ := by
              rw [eq_top_iff]; intro q _
              obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
              have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
              have hmap : (AddSubgroup.closure (Set.range a)).map π ≤
                  AddSubgroup.closure ({π (a j₁), π (a j₂)} : Set (G ⧸ K)) := by
                rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
                rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
                by_cases hjK : a j ∈ K
                · have hπ0 : π (a j) = 0 := (QuotientAddGroup.eq_zero_iff (a j)).mpr hjK
                  rw [hπ0]; exact AddSubgroup.zero_mem _
                · have hjout : j ∈ S_out := mem_filter.mpr ⟨mem_univ _, hjK⟩
                  rw [hSout_pair] at hjout
                  simp only [mem_insert, mem_singleton] at hjout
                  rcases hjout with rfl | rfl <;> exact AddSubgroup.subset_closure (by simp)
              exact hmap ⟨x, hx, rfl⟩
            have hR_ge3 : 3 ≤ (insert 0 (subseqSumsOn S_out (π ∘ a))).card := by
              have hsub4 : ({0, π (a j₁), π (a j₂), π (a j₁) + π (a j₂)} : Finset (G ⧸ K)) ⊆
                  insert 0 (subseqSumsOn S_out (π ∘ a)) := by
                intro q hq; simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁}, by rw [hSout_pair]; simp, ⟨j₁, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₂}, by rw [hSout_pair]; simp, ⟨j₂, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁, j₂}, by rw [hSout_pair], ⟨j₁, by simp⟩, by rw [Finset.sum_pair hj12]; rfl⟩)
              exact (coset_sum_two_ge_three hQ_ge3 (π (a j₁)) (π (a j₂)) hj1_nz hj2_nz hQ_gen).trans
                (Finset.card_le_card hsub4)
            have hcos := card_subseqSums_ge_of_coset_split a h0 K
            dsimp only at hcos
            change S_in.card + ((insert 0 (subseqSumsOn S_out (π ∘ a))).card - 1) * (S_in.card + 1) ≤
              (subseqSums a).card at hcos
            have h2mul : 2 * (S_in.card + 1) ≤ ((insert 0 (subseqSumsOn S_out (π ∘ a))).card - 1) * (S_in.card + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · push Not at hex_bad
            by_contra hlt
            let A := subseqSums a
            have hA_le : A.card + 2 ≤ 3 * k := by change (subseqSums a).card + 2 ≤ 3 * k; omega
            have hdrop : ∀ i : Fin (k + 1), 3 * k - 4 ≤ (subseqSums (a ∘ i.succAbove)).card := by
              intro i
              let a' := a ∘ i.succAbove
              let H' := AddSubgroup.closure (Set.range a')
              let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
              have h0' : 0 ∉ subseqSums a' := by
                intro hm; apply h0
                rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
                refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
                rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
              have h0H : 0 ∉ subseqSums aH := by
                intro hm; apply h0'
                rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
                exact mem_image.mpr ⟨0, hm, rfl⟩
              have hnotbadH : ¬ Bad1 aH := by
                rintro ⟨K, hK_cyc, hK_le1⟩
                rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le1
                apply hex_bad i
                refine ⟨K.map H'.subtype, ?_, ?_⟩
                · obtain ⟨g, hg⟩ := hK_cyc
                  refine ⟨⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩, ?_⟩
                  rintro ⟨x, ⟨y, hy, rfl⟩⟩
                  obtain ⟨m, hm⟩ := hg ⟨y, hy⟩
                  exact ⟨m, Subtype.ext (congrArg (fun z : K => z.1.1) hm)⟩
                · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
                  refine (Finset.card_le_card ?_).trans hK_le1
                  intro j hj
                  refine mem_filter.mpr ⟨mem_univ _, fun hmem => (mem_filter.mp hj).2 ?_⟩
                  exact ⟨aH j, hmem, rfl⟩
              have hIH := ih (by omega) H' (hasRankLeTwo_subgroup hG H') (hex_small i) aH h0H
                (closure_range_restrict a') hnotbadH
              have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
                rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                    Finset.card_image_of_injective _ Subtype.val_injective]
              change 3 * k - 4 ≤ (subseqSums a').card
              omega
            let X : Finset G := Finset.univ.image a
            have hX0 : (0 : G) ∉ X := by
              intro hmem; rcases mem_image.mp hmem with ⟨i, _, hi⟩
              exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using hi⟩)
            have hXgen : AddSubgroup.closure (X : Set G) = ⊤ := by
              have : (X : Set G) = Set.range a := by ext x; simp [X]
              rw [this]; exact hgen
            have hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 2 := by
              intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
              have h1 := card_vadd_sdiff_le_sub_succAbove a i
              have h2 := hdrop i
              change ((a i +ᵥ A) \ A).card ≤ A.card - (subseqSums (a ∘ i.succAbove)).card at h1
              omega
            let Y : Finset G := {a 0}
            let H := AddSubgroup.closure (Y : Set G)
            have hYX : Y ⊆ X := Finset.singleton_subset_iff.mpr (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
            have hH_eq : H = AddSubgroup.zmultiples (a 0) := by
              simp [H, Y, AddSubgroup.zmultiples_eq_closure]
            have hH_cyc : IsAddCyclic H := by rw [hH_eq]; exact isAddCyclic_zmultiples_aux (a 0)
            have hH_card : 3 ≤ Fintype.card H := by
              have ha0 : a 0 ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{0}, ⟨0, by simp⟩, by simpa using h⟩)
              have hge2 : 2 ≤ addOrderOf (a 0) := addOrderOf_ge_two ha0
              have hne2 : addOrderOf (a 0) ≠ 2 := hex2 0
              have hc : Fintype.card H = addOrderOf (a 0) := by
                rw [← Nat.card_eq_fintype_card, hH_eq, Nat.card_zmultiples]
              omega
            have hQ_card : 3 ≤ Fintype.card (G ⧸ H) :=
              hco.trans (coExp_le_card_quotient_of_cyclic hG H hH_cyc)
            have h29 := min_card_le_sq 2 (by omega) X Y A hX0 hXgen hYX hXbd H rfl hH_card hQ_card
            have hA_ge7 : 7 ≤ A.card := by
              have hB := theorem_B (k + 1) hk G hG (by omega) a h0 hgen
              change 2 * (k + 1) - 1 ≤ A.card at hB
              omega
            have hcompl_le4 : (Finset.univ \ A).card ≤ 4 := by
              rcases min_le_iff.mp h29 with h1 | h2 <;> omega
            obtain ⟨hd, he, hde, hcardG, _⟩ := rankLeTwo_params hG
            have he_ge3 : 3 ≤ AddMonoid.exponent G :=
              hco.trans (Nat.le_of_dvd (by omega) hde)
            have hcompl_add : (Finset.univ \ A).card + A.card = Fintype.card G := by
              have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
              rwa [Finset.card_univ] at this
            have hmul3 : 3 * coExp G + 3 * AddMonoid.exponent G ≤
                coExp G * AddMonoid.exponent G + 9 := by nlinarith
            by_cases hc1 : (Finset.univ \ A).card ≤ 1
            · have hdav := davenport_rankLeTwo hG a h0
              omega
            · have h0_in_c : (0 : G) ∈ Finset.univ \ A := mem_sdiff.mpr ⟨mem_univ _, h0⟩
              have hne_c : ((Finset.univ \ A).erase 0).Nonempty := by
                apply Finset.card_pos.mp
                rw [Finset.card_erase_of_mem h0_in_c]
                omega
              rcases hne_c with ⟨y, hy⟩
              have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
              have hyA : y ∉ A := (mem_sdiff.mp (Finset.mem_of_mem_erase hy)).2
              have h0_snoc := zero_notMem_subseqSums_snoc a y h0 hy0 hyA
              have hdav := davenport_rankLeTwo hG (Fin.snoc (α := fun _ => G) a (-y)) h0_snoc
              omega

set_option maxHeartbeats 400000 in
/-- Theorem 1.2 (Yuan 2009): Rank-2 with coExp >= 5, k >= 5, not Bad2 -> |Σ(a)| >= 4k - 9 -/
theorem theorem_1_2 : ∀ k : ℕ, 5 ≤ k →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      HasRankLeTwo G → 5 ≤ coExp G →
      ∀ (a : Fin k → G), 0 ∉ subseqSums a → AddSubgroup.closure (Set.range a) = ⊤ →
        ¬ Bad2 a → 4 * k - 9 ≤ (subseqSums a).card := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk G _ _ _ hG hco a h0 hgen hnotbad
    classical
    by_cases hk4 : k = 4
    · subst hk4
      have hnotbad1 : ¬ Bad1 a := fun ⟨K, hK, hle⟩ => hnotbad ⟨K, hK, by omega⟩
      have h11 := theorem_1_1 5 (by omega) G hG (by omega) a h0 hgen hnotbad1
      omega
    · have hk5 : 5 ≤ k := by omega
      by_cases hex2 : ∃ i : Fin (k + 1), addOrderOf (a i) = 2
      · rcases hex2 with ⟨i, hord⟩
        let K := AddSubgroup.zmultiples (a i)
        obtain ⟨h0_bar, hgen_bar, hcard_bar⟩ := order_two_quotient_bound a i h0 hgen hord
        have hco_bar : 2 ≤ coExp (G ⧸ K) := coExp_quot_order_two_ge_two hG (by omega) (a i) hord
        have hB := theorem_B k (by omega) (G ⧸ K) (hasRankLeTwo_quotient hG K) hco_bar
          (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove) h0_bar hgen_bar
        change 2 * (subseqSums (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove)).card + 1 ≤
          (subseqSums a).card at hcard_bar
        omega
      · push Not at hex2
        by_cases hex_small : ∃ i : Fin (k + 1),
            coExp (AddSubgroup.closure (Set.range (a ∘ i.succAbove))) < 5
        · rcases hex_small with ⟨i, hi_lt⟩
          let a' := a ∘ i.succAbove
          let H' := AddSubgroup.closure (Set.range a')
          change coExp H' < 5 at hi_lt
          have hH'_rk := hasRankLeTwo_subgroup hG H'
          obtain ⟨hd', _, _, _, _⟩ := rankLeTwo_params hH'_rk
          by_cases hd1 : coExp H' = 1
          · exfalso; apply hnotbad
            refine ⟨H', isAddCyclic_of_coExp_eq_one hH'_rk hd1, ?_⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            have hsub : (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ H') ⊆ {i} := by
              intro j hj
              have hjn : a j ∉ H' := (mem_filter.mp hj).2
              by_contra hji
              have hji' : j ≠ i := by simpa using hji
              obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji'
              exact hjn (AddSubgroup.subset_closure ⟨m, rfl⟩)
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hco2 : 2 ≤ coExp H' := by omega
            have hnot : a i ∉ H' := by
              intro hmem
              have htop : H' = ⊤ := by
                rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
                rintro _ ⟨j, rfl⟩
                by_cases hji : j = i
                · exact hji ▸ hmem
                · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                  exact AddSubgroup.subset_closure ⟨m, rfl⟩
              have heqv : H' ≃+ G := (AddEquiv.subsemigroupCongr (by rw [htop])).trans AddSubgroup.topEquiv
              have hco_eq : coExp H' = coExp G := by
                simp only [coExp, Fintype.card_congr heqv.toEquiv, addEquiv_exponent_eq heqv]
              omega
            let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
            have h0' : 0 ∉ subseqSums a' := by
              intro hm; apply h0
              rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
              refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
              rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
            have h0H : 0 ∉ subseqSums aH := by
              intro hm; apply h0'
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
              exact mem_image.mpr ⟨0, hm, rfl⟩
            have hB := theorem_B k (by omega) H' hH'_rk hco2 aH h0H (closure_range_restrict a')
            have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                  Finset.card_image_of_injective _ Subtype.val_injective]
            have h1 := card_subseqSums_ge_of_notMem_closure a i h0 hnot
            change 2 * (subseqSums a').card + 1 ≤ (subseqSums a).card at h1
            omega
        · push Not at hex_small
          by_cases hex_bad : ∃ i : Fin (k + 1), Bad2 (a ∘ i.succAbove)
          · rcases hex_bad with ⟨i, K, hK_cyc, hK_le2⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le2
            let S_in := Finset.univ.filter fun j : Fin (k + 1) => a j ∈ K
            let S_out := Finset.univ.filter fun j : Fin (k + 1) => a j ∉ K
            have hSout_ge3 : 3 ≤ S_out.card := by
              by_contra hlt
              apply hnotbad
              refine ⟨K, hK_cyc, ?_⟩
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              change S_out.card ≤ 2; omega
            have hSout_le3 : S_out.card ≤ 3 := by
              have hsub : S_out.erase i ⊆ (Finset.univ.filter fun m : Fin k => a (i.succAbove m) ∉ K).image i.succAbove := by
                intro j hj
                rcases mem_erase.mp hj with ⟨hji, hjout⟩
                obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hjout).2⟩, rfl⟩
              have h1 := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hK_le2
              have h2 := Finset.pred_card_le_card_erase (s := S_out) (a := i)
              omega
            have hSout_eq3 : S_out.card = 3 := by omega
            have hSin_eq : S_in.card = k - 2 := by
              have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
                (p := fun j => a j ∈ K)
              rw [Finset.card_univ, Fintype.card_fin] at hpart
              change S_in.card + S_out.card = k + 1 at hpart
              omega
            obtain ⟨j₁, j₂, j₃, hj12, hj13, hj23, hSout_triple⟩ := Finset.card_eq_three.mp hSout_eq3
            let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
            have hQ_ge4 : 4 ≤ Fintype.card (G ⧸ K) :=
              (by omega : 4 ≤ coExp G).trans (coExp_le_card_quotient_of_cyclic hG K hK_cyc)
            have hj1_nz : π (a j₁) ≠ 0 := fun hz =>
              (mem_filter.mp (hSout_triple ▸ by simp : j₁ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hj2_nz : π (a j₂) ≠ 0 := fun hz =>
              (mem_filter.mp (hSout_triple ▸ by simp : j₂ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hj3_nz : π (a j₃) ≠ 0 := fun hz =>
              (mem_filter.mp (hSout_triple ▸ by simp : j₃ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hQ_gen : AddSubgroup.closure ({π (a j₁), π (a j₂), π (a j₃)} : Set (G ⧸ K)) = ⊤ := by
              rw [eq_top_iff]; intro q _
              obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
              have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
              have hmap : (AddSubgroup.closure (Set.range a)).map π ≤
                  AddSubgroup.closure ({π (a j₁), π (a j₂), π (a j₃)} : Set (G ⧸ K)) := by
                rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
                rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
                by_cases hjK : a j ∈ K
                · have hπ0 : π (a j) = 0 := (QuotientAddGroup.eq_zero_iff (a j)).mpr hjK
                  rw [hπ0]; exact AddSubgroup.zero_mem _
                · have hjout : j ∈ S_out := mem_filter.mpr ⟨mem_univ _, hjK⟩
                  rw [hSout_triple] at hjout
                  simp only [mem_insert, mem_singleton] at hjout
                  rcases hjout with rfl | rfl | rfl <;> exact AddSubgroup.subset_closure (by simp)
              exact hmap ⟨x, hx, rfl⟩
            have hR_ge4 : 4 ≤ (insert 0 (subseqSumsOn S_out (π ∘ a))).card := by
              have hsub8 : ({0, π (a j₁), π (a j₂), π (a j₃),
                  π (a j₁) + π (a j₂), π (a j₁) + π (a j₃), π (a j₂) + π (a j₃),
                  π (a j₁) + π (a j₂) + π (a j₃)} : Finset (G ⧸ K)) ⊆
                  insert 0 (subseqSumsOn S_out (π ∘ a)) := by
                intro q hq; simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁}, by rw [hSout_triple]; simp, ⟨j₁, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₂}, by rw [hSout_triple]; simp, ⟨j₂, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₃}, by rw [hSout_triple]; simp, ⟨j₃, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁, j₂}, by rw [hSout_triple]; intro u hu; rcases (by simpa using hu : u = j₁ ∨ u = j₂) with rfl | rfl <;> simp, ⟨j₁, by simp⟩,
                      by rw [Finset.sum_pair hj12]; rfl⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁, j₃}, by rw [hSout_triple]; intro u hu; rcases (by simpa using hu : u = j₁ ∨ u = j₃) with rfl | rfl <;> simp, ⟨j₁, by simp⟩,
                      by rw [Finset.sum_pair hj13]; rfl⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₂, j₃}, by rw [hSout_triple]; intro u hu; rcases (by simpa using hu : u = j₂ ∨ u = j₃) with rfl | rfl <;> simp, ⟨j₂, by simp⟩,
                      by rw [Finset.sum_pair hj23]; rfl⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁, j₂, j₃}, by rw [hSout_triple], ⟨j₁, by simp⟩,
                      by rw [Finset.sum_insert (by simp [hj12, hj13]), Finset.sum_pair hj23]; simp [add_assoc]⟩)
              exact (coset_sum_three_ge_four hQ_ge4 _ _ _ hj1_nz hj2_nz hj3_nz hQ_gen).trans
                (Finset.card_le_card hsub8)
            have hcos := card_subseqSums_ge_of_coset_split a h0 K
            dsimp only at hcos
            change S_in.card + ((insert 0 (subseqSumsOn S_out (π ∘ a))).card - 1) * (S_in.card + 1) ≤
              (subseqSums a).card at hcos
            have h3mul : 3 * (S_in.card + 1) ≤
                ((insert 0 (subseqSumsOn S_out (π ∘ a))).card - 1) * (S_in.card + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · push Not at hex_bad
            by_contra hlt
            let A := subseqSums a
            have hA_le : A.card + 6 ≤ 4 * k := by change (subseqSums a).card + 6 ≤ 4 * k; omega
            have hdrop : ∀ i : Fin (k + 1), 4 * k - 9 ≤ (subseqSums (a ∘ i.succAbove)).card := by
              intro i
              let a' := a ∘ i.succAbove
              let H' := AddSubgroup.closure (Set.range a')
              let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
              have h0' : 0 ∉ subseqSums a' := by
                intro hm; apply h0
                rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
                refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
                rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
              have h0H : 0 ∉ subseqSums aH := by
                intro hm; apply h0'
                rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
                exact mem_image.mpr ⟨0, hm, rfl⟩
              have hnotbadH : ¬ Bad2 aH := by
                rintro ⟨K, hK_cyc, hK_le2⟩
                rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le2
                apply hex_bad i
                refine ⟨K.map H'.subtype, ?_, ?_⟩
                · obtain ⟨g, hg⟩ := hK_cyc
                  refine ⟨⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩, ?_⟩
                  rintro ⟨x, ⟨y, hy, rfl⟩⟩
                  obtain ⟨m, hm⟩ := hg ⟨y, hy⟩
                  exact ⟨m, Subtype.ext (congrArg (fun z : K => z.1.1) hm)⟩
                · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
                  refine (Finset.card_le_card ?_).trans hK_le2
                  intro j hj
                  refine mem_filter.mpr ⟨mem_univ _, fun hmem => (mem_filter.mp hj).2 ?_⟩
                  exact ⟨aH j, hmem, rfl⟩
              have hIH := ih hk5 H' (hasRankLeTwo_subgroup hG H') (hex_small i) aH h0H
                (closure_range_restrict a') hnotbadH
              have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
                rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                    Finset.card_image_of_injective _ Subtype.val_injective]
              change 4 * k - 9 ≤ (subseqSums a').card
              omega
            let X : Finset G := Finset.univ.image a
            have hX0 : (0 : G) ∉ X := by
              intro hmem; rcases mem_image.mp hmem with ⟨i, _, hi⟩
              exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using hi⟩)
            have hXgen : AddSubgroup.closure (X : Set G) = ⊤ := by
              have : (X : Set G) = Set.range a := by ext x; simp [X]
              rw [this]; exact hgen
            have hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 3 := by
              intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
              have h1 := card_vadd_sdiff_le_sub_succAbove a i
              have h2 := hdrop i
              change ((a i +ᵥ A) \ A).card ≤ A.card - (subseqSums (a ∘ i.succAbove)).card at h1
              omega
            obtain ⟨hd, he, hde, hcardG, ⟨eqv⟩⟩ := rankLeTwo_params hG
            have he_ge5 : 5 ≤ AddMonoid.exponent G :=
              hco.trans (Nat.le_of_dvd (by omega) hde)
            have hex4 : ∃ i₀ : Fin (k + 1), 4 ≤ addOrderOf (a i₀) := by
              by_contra hall
              push Not at hall
              have h3all : ∀ i : Fin (k + 1), 3 • a i = 0 := by
                intro i
                have hai_nz : a i ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using h⟩)
                have hge2 : 2 ≤ addOrderOf (a i) := addOrderOf_ge_two hai_nz
                have hne2 : addOrderOf (a i) ≠ 2 := hex2 i
                have hlt4 := hall i
                have heq3 : addOrderOf (a i) = 3 := by omega
                rw [← heq3]; exact addOrderOf_nsmul_eq_zero (a i)
              have h3G : ∀ x : G, 3 • x = 0 := by
                intro x
                have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                have hsub : AddSubgroup.closure (Set.range a) ≤ (nsmulAddMonoidHom 3 : G →+ G).ker := by
                  rw [AddSubgroup.closure_le]
                  rintro _ ⟨i, rfl⟩
                  exact h3all i
                exact hsub hx
              have hdvd3 : AddMonoid.exponent G ∣ 3 :=
                AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h3G
              have hle3 : AddMonoid.exponent G ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
              omega
            rcases hex4 with ⟨i₀, hi₀_ord⟩
            let Y : Finset G := {a i₀}
            let H := AddSubgroup.closure (Y : Set G)
            have hYX : Y ⊆ X := Finset.singleton_subset_iff.mpr (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩)
            have hH_eq : H = AddSubgroup.zmultiples (a i₀) := by
              simp [H, Y, AddSubgroup.zmultiples_eq_closure]
            have hH_cyc : IsAddCyclic H := by rw [hH_eq]; exact isAddCyclic_zmultiples_aux (a i₀)
            have hH_card : 4 ≤ Fintype.card H := by
              have hc : Fintype.card H = addOrderOf (a i₀) := by
                rw [← Nat.card_eq_fintype_card, hH_eq, Nat.card_zmultiples]
              omega
            have hQ_card : 4 ≤ Fintype.card (G ⧸ H) :=
              (by omega : 4 ≤ coExp G).trans (coExp_le_card_quotient_of_cyclic hG H hH_cyc)
            have h29 := min_card_le_sq 3 (by omega) X Y A hX0 hXgen hYX hXbd H rfl hH_card hQ_card
            have hA_ge11 : 11 ≤ A.card := by
              have hB := theorem_B (k + 1) (by omega) G hG (by omega) a h0 hgen
              change 2 * (k + 1) - 1 ≤ A.card at hB
              omega
            have hcompl_le9 : (Finset.univ \ A).card ≤ 9 := by
              rcases min_le_iff.mp h29 with h1 | h2 <;> omega
            have hcompl_add : (Finset.univ \ A).card + A.card = Fintype.card G := by
              have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
              rwa [Finset.card_univ] at this
            by_cases hc1 : (Finset.univ \ A).card ≤ 1
            · have hdav := davenport_rankLeTwo hG a h0
              have hmul : 4 * coExp G + 4 * AddMonoid.exponent G ≤
                  coExp G * AddMonoid.exponent G + 16 := by nlinarith
              omega
            · have h0_in_c : (0 : G) ∈ Finset.univ \ A := mem_sdiff.mpr ⟨mem_univ _, h0⟩
              have hne_c : ((Finset.univ \ A).erase 0).Nonempty := by
                apply Finset.card_pos.mp
                rw [Finset.card_erase_of_mem h0_in_c]
                omega
              rcases hne_c with ⟨y, hy⟩
              have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
              have hyA : y ∉ A := (mem_sdiff.mp (Finset.mem_of_mem_erase hy)).2
              have h0_snoc := zero_notMem_subseqSums_snoc a y h0 hy0 hyA
              have hdav := davenport_rankLeTwo hG (Fin.snoc (α := fun _ => G) a (-y)) h0_snoc
              by_cases hd6 : 6 ≤ coExp G
              · have he6 : 6 ≤ AddMonoid.exponent G :=
                  hd6.trans (Nat.le_of_dvd (by omega) hde)
                have hmul : 4 * coExp G + 4 * AddMonoid.exponent G + 4 ≤
                    coExp G * AddMonoid.exponent G + 16 := by nlinarith
                omega
              · have hd5 : coExp G = 5 := by omega
                by_cases he5 : AddMonoid.exponent G = 5
                · have hk_le6 : k ≤ 6 := by omega
                  by_cases hk5' : k = 5
                  · subst hk5'; rw [hd5, he5] at hcardG; omega
                  · have hk6 : k = 6 := by omega
                    subst hk6
                    rw [hd5, he5] at eqv
                    have h0_z5 := (zero_notMem_subseqSums_comp_addEquiv eqv a).mpr h0
                    have h19 := zmod5_sq_len7 (eqv ∘ a) h0_z5
                    rw [card_subseqSums_comp_addEquiv eqv a] at h19
                    change 19 ≤ A.card at h19
                    omega
                · rcases hde with ⟨q, hq⟩
                  have hq2 : 2 ≤ q := by
                    by_contra hq1
                    have : q = 0 ∨ q = 1 := by omega
                    rcases this with rfl | rfl <;> omega
                  have he10 : 10 ≤ AddMonoid.exponent G := by nlinarith
                  have hmul : 4 * coExp G + 4 * AddMonoid.exponent G + 6 ≤
                      coExp G * AddMonoid.exponent G + 16 := by nlinarith
                  omega

/-- Main target theorem H3 (Yuan 2009, Theorem 1.4 for ZMod n x ZMod n) -/
theorem H3_proof : ∀ n : ℕ, 4 ≤ n → ∀ a : Fin (n - 1 + 3) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 4 - 1 ≤ (subseqSums a).card := by
  intro n hn a h0
  classical
  have : NeZero n := ⟨by omega⟩
  have hG : HasRankLeTwo (ZMod n × ZMod n) := hasRankLeTwo_zmod_prod n
  let H := AddSubgroup.closure (Set.range a)
  let aH : Fin (n - 1 + 3) → H := fun i => ⟨a i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have hH_rk : HasRankLeTwo H := hasRankLeTwo_subgroup hG H
  have h0H : 0 ∉ subseqSums aH := by
    intro hm; apply h0
    rw [← subseqSums_restrict H a (fun i => AddSubgroup.subset_closure ⟨i, rfl⟩)]
    exact mem_image.mpr ⟨0, hm, rfl⟩
  have hgenH : AddSubgroup.closure (Set.range aH) = ⊤ := closure_range_restrict a
  have hcard_eq : (subseqSums aH).card = (subseqSums a).card := by
    rw [← subseqSums_restrict H a (fun i => AddSubgroup.subset_closure ⟨i, rfl⟩),
        Finset.card_image_of_injective _ Subtype.val_injective]
  rw [← hcard_eq]
  obtain ⟨hd, he, hde, hcardH, _⟩ := rankLeTwo_params hH_rk
  have hexp_le : AddMonoid.exponent H ≤ n := by
    have hdvd : AddMonoid.exponent H ∣ n :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
        apply Subtype.ext
        change n • x.1 = 0
        ext <;> simp [nsmul_eq_mul]
    exact Nat.le_of_dvd (by omega) hdvd
  have hdav := davenport_rankLeTwo hH_rk aH h0H
  have hco_ge4 : 4 ≤ coExp H := by omega
  by_cases hco4 : coExp H = 4
  · have he_eq : AddMonoid.exponent H = n := by omega
    have hall : ∀ y : H, y ≠ 0 → y ∈ subseqSums aH := by
      intro y hy0
      by_contra hny
      have h0s := zero_notMem_subseqSums_snoc aH y h0H hy0 hny
      have hdav' := davenport_rankLeTwo hH_rk (Fin.snoc (α := fun _ => H) aH (-y)) h0s
      omega
    have heq : subseqSums aH = Finset.univ.erase 0 := by
      ext y
      simp only [mem_erase, mem_univ, and_true]
      exact ⟨fun h h0' => h0H (h0' ▸ h), hall y⟩
    rw [heq, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, hcardH, hco4, he_eq]
    omega
  · have hco5 : 5 ≤ coExp H := by omega
    have hnotbad2 : ¬ Bad2 aH := by
      rintro ⟨K, hK_cyc, hK_le2⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le2
      have hK_card : Fintype.card K ≤ n :=
        (card_cyclic_le_exponent hH_rk K hK_cyc).trans hexp_le
      let S_in := Finset.univ.filter fun i : Fin (n - 1 + 3) => aH i ∈ K
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n - 1 + 3)))) (p := fun i => aH i ∈ K)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hSin_ge : n ≤ S_in.card := by change S_in.card + _ = _ at hpart; omega
      have h0_in : 0 ∉ subseqSumsOn S_in aH :=
        fun h => h0H (subseqSumsOn_mono (Finset.subset_univ S_in) aH h)
      have hin_ge := card_subseqSumsOn_ge_card S_in aH h0_in
      have hsub_K : subseqSumsOn S_in aH ⊆ (Finset.univ.filter fun x : H => x ∈ K).erase 0 := by
        intro x hx
        refine mem_erase.mpr ⟨fun h => h0_in (h ▸ hx), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rcases (mem_subseqSumsOn_iff _ _ _).mp hx with ⟨I, hIS, _, rfl⟩
        exact K.sum_mem fun i hi => (mem_filter.mp (hIS hi)).2
      have hle_K : (subseqSumsOn S_in aH).card ≤ Fintype.card K - 1 := by
        have h0K : (0 : H) ∈ Finset.univ.filter fun x : H => x ∈ K :=
          mem_filter.mpr ⟨mem_univ _, K.zero_mem⟩
        have hc := Finset.card_le_card hsub_K
        rw [Finset.card_erase_of_mem h0K, ← Fintype.card_subtype] at hc
        exact hc
      omega
    have h12 := theorem_1_2 (n - 1 + 3) (by omega) H hH_rk hco5 aH h0H hgenH hnotbad2
    omega

end MainTheorems

end H3Proof

namespace H4Proof

open Finset
open scoped Pointwise
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open H3Proof

/-- t = 2 (Gao-Li-Peng-Sun 2008): immediate from theorem_1_1 and davenport_rankLeTwo. -/
theorem H2_proof : OMA_T1Dispatch.H2 := by
  intro n hn a h0
  classical
  have : NeZero n := ⟨by omega⟩
  have hG : HasRankLeTwo (ZMod n × ZMod n) := hasRankLeTwo_zmod_prod n
  let H := AddSubgroup.closure (Set.range a)
  let aH : Fin (n - 1 + 2) → H := fun i => ⟨a i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have hH_rk : HasRankLeTwo H := hasRankLeTwo_subgroup hG H
  have h0H : 0 ∉ subseqSums aH := by
    intro hm; apply h0
    rw [← subseqSums_restrict H a (fun i => AddSubgroup.subset_closure ⟨i, rfl⟩)]
    exact mem_image.mpr ⟨0, hm, rfl⟩
  have hgenH : AddSubgroup.closure (Set.range aH) = ⊤ := closure_range_restrict a
  have hcard_eq : (subseqSums aH).card = (subseqSums a).card := by
    rw [← subseqSums_restrict H a (fun i => AddSubgroup.subset_closure ⟨i, rfl⟩),
        Finset.card_image_of_injective _ Subtype.val_injective]
  rw [← hcard_eq]
  obtain ⟨hd, he, hde, hcardH, _⟩ := rankLeTwo_params hH_rk
  have hexp_le : AddMonoid.exponent H ≤ n := by
    have hdvd : AddMonoid.exponent H ∣ n :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
        apply Subtype.ext
        change n • x.1 = 0
        ext <;> simp [nsmul_eq_mul]
    exact Nat.le_of_dvd (by omega) hdvd
  have hdav := davenport_rankLeTwo hH_rk aH h0H
  have hco_ge3 : 3 ≤ coExp H := by omega
  have hnotbad1 : ¬ Bad1 aH := by
    rintro ⟨K, hK_cyc, hK_le1⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le1
    have hK_card : Fintype.card K ≤ n :=
      (card_cyclic_le_exponent hH_rk K hK_cyc).trans hexp_le
    let S_in := Finset.univ.filter fun i : Fin (n - 1 + 2) => aH i ∈ K
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n - 1 + 2)))) (p := fun i => aH i ∈ K)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hSin_ge : n ≤ S_in.card := by change S_in.card + _ = _ at hpart; omega
    have h0_in : 0 ∉ subseqSumsOn S_in aH :=
      fun h => h0H (subseqSumsOn_mono (Finset.subset_univ S_in) aH h)
    have hin_ge := card_subseqSumsOn_ge_card S_in aH h0_in
    have hsub_K : subseqSumsOn S_in aH ⊆ (Finset.univ.filter fun x : H => x ∈ K).erase 0 := by
      intro x hx
      refine mem_erase.mpr ⟨fun h => h0_in (h ▸ hx), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rcases (mem_subseqSumsOn_iff _ _ _).mp hx with ⟨I, hIS, _, rfl⟩
      exact K.sum_mem fun i hi => (mem_filter.mp (hIS hi)).2
    have hle_K : (subseqSumsOn S_in aH).card ≤ Fintype.card K - 1 := by
      have h0K : (0 : H) ∈ Finset.univ.filter fun x : H => x ∈ K :=
        mem_filter.mpr ⟨mem_univ _, K.zero_mem⟩
      have hc := Finset.card_le_card hsub_K
      rw [Finset.card_erase_of_mem h0K, ← Fintype.card_subtype] at hc
      exact hc
    omega
  have h11 := theorem_1_1 (n - 1 + 2) (by omega) H hH_rk hco_ge3 aH h0H hgenH hnotbad1
  omega

/-! ### Section 7: Rank-2 coExp helpers and 4-element coset lemma for t = 4 -/

def Bad3 {G : Type*} [AddCommGroup G] {k : ℕ} (a : Fin k → G) : Prop :=
  ∃ K : AddSubgroup G, IsAddCyclic K ∧ Nat.card {i : Fin k // a i ∉ K} ≤ 3

def Co2Bad1 {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} (a : Fin k → G) : Prop :=
  ∃ L : AddSubgroup G, haveI : Fintype L := Fintype.ofFinite L
    coExp L ≤ 2 ∧ Nat.card {i : Fin k // a i ∉ L} ≤ 1

lemma coExp_quot_order_two_ge_three {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (hco : 6 ≤ coExp G) (g : G) (hg : addOrderOf g = 2)
    [Fintype (G ⧸ AddSubgroup.zmultiples g)] :
    3 ≤ coExp (G ⧸ AddSubgroup.zmultiples g) := by
  classical
  let K := AddSubgroup.zmultiples g
  have hQ_rk := hasRankLeTwo_quotient hG K
  obtain ⟨_, he, _, hcardG, _⟩ := rankLeTwo_params hG
  obtain ⟨_, heQ, _, hcardQ, _⟩ := rankLeTwo_params hQ_rk
  have hK_card : Fintype.card K = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, hg]
  have hlag : Fintype.card G = Fintype.card (G ⧸ K) * Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  have hexp_le : AddMonoid.exponent (G ⧸ K) ≤ AddMonoid.exponent G := by
    have hdvd : AddMonoid.exponent (G ⧸ K) ∣ AddMonoid.exponent G :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun q => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
        rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero]
    exact Nat.le_of_dvd (by omega) hdvd
  have hmul : 6 * AddMonoid.exponent G ≤ 2 * (coExp (G ⧸ K) * AddMonoid.exponent G) := by
    have h1 : 6 * AddMonoid.exponent G ≤ Fintype.card G := by
      rw [hcardG]; exact Nat.mul_le_mul_right _ hco
    have h2 : Fintype.card (G ⧸ K) ≤ coExp (G ⧸ K) * AddMonoid.exponent G := by
      rw [hcardQ]; exact Nat.mul_le_mul_left _ hexp_le
    rw [hlag, hK_card] at h1
    omega
  nlinarith

lemma coExp_congr_fintype {G : Type*} [AddCommGroup G] (i1 i2 : Fintype G) :
    @coExp G _ i1 = @coExp G _ i2 := by
  simp only [coExp]
  congr 1
  exact @Fintype.card_congr G G i1 i2 (Equiv.refl G)

private lemma zsmul_eq_zmod_val_nsmul {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]
    (x : G) (hn : n • x = 0) (z : ℤ) : (z : ZMod n).val • x = z • x := by
  rw [← natCast_zsmul]
  have hcast : ((z : ZMod n).val : ℤ) = z % (n : ℤ) := ZMod.val_intCast z
  rw [hcast]
  have hnz : (n : ℤ) • x = 0 := by rwa [natCast_zsmul]
  have hdiv : z % (n : ℤ) = z - (n : ℤ) * (z / (n : ℤ)) := by
    have h := Int.mul_ediv_add_emod z (n : ℤ); omega
  calc (z % (n : ℤ)) • x = (z - (n : ℤ) * (z / (n : ℤ))) • x := by rw [hdiv]
    _ = z • x - ((n : ℤ) * (z / (n : ℤ))) • x := by rw [sub_zsmul, ← sub_eq_add_neg]
    _ = z • x - (z / (n : ℤ)) • ((n : ℤ) • x) := by rw [mul_comm, mul_zsmul]
    _ = z • x := by rw [hnz, smul_zero, sub_zero]

lemma card_subseqSums_ge_of_coset_split_strong {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (a : Fin m → G) (h0 : 0 ∉ subseqSums a) (L : AddSubgroup G)
    [DecidableEq (G ⧸ L)] [DecidablePred (· ∈ L)] :
    let π := QuotientAddGroup.mk' L
    let S_in := Finset.univ.filter fun j : Fin m => a j ∈ L
    let S_out := Finset.univ.filter fun j : Fin m => a j ∉ L
    (insert 0 (subseqSumsOn S_out (π ∘ a))).card * (insert 0 (subseqSumsOn S_in a)).card - 1 ≤
      (subseqSums a).card := by
  classical
  dsimp only
  let π := QuotientAddGroup.mk' L
  let S_in := Finset.univ.filter fun j : Fin m => a j ∈ L
  let S_out := Finset.univ.filter fun j : Fin m => a j ∉ L
  let R := insert 0 (subseqSumsOn S_out (π ∘ a))
  let I0 := insert 0 (subseqSumsOn S_in a)
  have hdisj_S : Disjoint S_in S_out := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have h0_in : (0 : G) ∉ subseqSumsOn S_in a := fun h =>
    h0 (subseqSumsOn_mono (Finset.subset_univ S_in) a h)
  have hI0_card : I0.card = (subseqSumsOn S_in a).card + 1 := Finset.card_insert_of_notMem h0_in
  have hfib0 : (subseqSumsOn S_in a).card ≤ ((subseqSums a).filter fun x => π x = 0).card := by
    apply Finset.card_le_card; intro x hx
    refine mem_filter.mpr ⟨subseqSumsOn_mono (Finset.subset_univ S_in) a hx, ?_⟩
    rcases (mem_subseqSumsOn_iff _ _ _).mp hx with ⟨I, hIsub, _, rfl⟩
    have hmemL : ∑ j ∈ I, a j ∈ L := L.sum_mem fun j hj => (mem_filter.mp (hIsub hj)).2
    exact (QuotientAddGroup.eq_zero_iff _).mpr hmemL
  have hfib_nz : ∀ q ∈ R.erase 0, I0.card ≤ ((subseqSums a).filter fun x => π x = q).card := by
    intro q hq
    have hq_nz : q ≠ 0 := Finset.ne_of_mem_erase hq
    have hq_out : q ∈ subseqSumsOn S_out (π ∘ a) := by
      rcases mem_insert.mp (Finset.mem_of_mem_erase hq) with h | h
      · exact absurd h hq_nz
      · exact h
    rcases (mem_subseqSumsOn_iff _ _ _).mp hq_out with ⟨Jq, hJq_sub, hJq_ne, hJq_sum⟩
    let u := ∑ j ∈ Jq, a j
    have hπu : π u = q := by rw [map_sum]; exact hJq_sum
    have hsub : (u +ᵥ I0) ⊆ (subseqSums a).filter fun x => π x = q := by
      intro x hx
      rcases Finset.mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
      rcases mem_insert.mp hy with rfl | hy_in
      · refine mem_filter.mpr ⟨(mem_subseqSums_iff a _).mpr ⟨Jq, hJq_ne, by simp [vadd_eq_add, u]⟩, ?_⟩
        simp [vadd_eq_add, hπu]
      · rcases (mem_subseqSumsOn_iff _ _ _).mp hy_in with ⟨Iy, hIy_sub, _, rfl⟩
        have hd : Disjoint Jq Iy := Disjoint.mono hJq_sub hIy_sub hdisj_S.symm
        have hmemL : ∑ j ∈ Iy, a j ∈ L := L.sum_mem fun j hj => (mem_filter.mp (hIy_sub hj)).2
        have hπy : π (∑ j ∈ Iy, a j) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hmemL
        refine mem_filter.mpr ⟨(mem_subseqSums_iff a _).mpr
          ⟨Jq ∪ Iy, hJq_ne.mono Finset.subset_union_left, by rw [Finset.sum_union hd]; rfl⟩, ?_⟩
        rw [vadd_eq_add, map_add, hπu, hπy, add_zero]
    calc I0.card = (u +ᵥ I0).card := (Finset.card_vadd_finset u I0).symm
      _ ≤ ((subseqSums a).filter fun x => π x = q).card := Finset.card_le_card hsub
  have hsum_le : ∑ q ∈ R, ((subseqSums a).filter fun x => π x = q).card ≤ (subseqSums a).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := subseqSums a) (f := π) (t := Finset.univ)
      (fun _ _ => mem_univ _)
    rw [h]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ R)
  have h0R : (0 : G ⧸ L) ∈ R := mem_insert_self _ _
  have hsplit := Finset.add_sum_erase R (fun q => ((subseqSums a).filter fun x => π x = q).card) h0R
  have hrest : (R.card - 1) * I0.card ≤ ∑ q ∈ R.erase 0, ((subseqSums a).filter fun x => π x = q).card := by
    calc (R.card - 1) * I0.card = (R.erase 0).card * I0.card := by rw [Finset.card_erase_of_mem h0R]
      _ = ∑ _q ∈ R.erase 0, I0.card := by simp
      _ ≤ _ := Finset.sum_le_sum hfib_nz
  have hR_pos : 1 ≤ R.card := Finset.card_pos.mpr ⟨0, h0R⟩
  have hmul_eq : R.card * I0.card = I0.card + (R.card - 1) * I0.card := by
    cases hR : R.card with
    | zero => omega
    | succ r => simp [Nat.succ_mul, add_comm]
  change R.card * I0.card - 1 ≤ (subseqSums a).card
  omega

lemma coExp_comap_order_two_le_two {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (g : G) (hg : addOrderOf g = 2)
    (Lbar : AddSubgroup (G ⧸ AddSubgroup.zmultiples g)) (hLbar : IsAddCyclic Lbar) :
    haveI : Fintype (Lbar.comap (QuotientAddGroup.mk' (AddSubgroup.zmultiples g))) :=
      Fintype.ofFinite _
    coExp (Lbar.comap (QuotientAddGroup.mk' (AddSubgroup.zmultiples g))) ≤ 2 := by
  classical
  let K := AddSubgroup.zmultiples g
  let π := QuotientAddGroup.mk' K
  let L := Lbar.comap π
  have hL_rk := hasRankLeTwo_subgroup hG L
  obtain ⟨_, heL, _, hcardL, _⟩ := rankLeTwo_params hL_rk
  let φ : L →+ Lbar :=
    { toFun := fun x => ⟨π x.1, x.2⟩
      map_zero' := by ext; exact map_zero π
      map_add' := fun x y => by ext; exact map_add π x.1 y.1 }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    exact ⟨⟨x, hq⟩, rfl⟩
  have hker_card : Fintype.card φ.ker = 2 := by
    have hK_card : Fintype.card K = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, hg]
    have heqv : φ.ker ≃ K :=
      { toFun := fun x => ⟨x.1.1, by
          have h0 : φ x.1 = 0 := x.2
          have h0' : π x.1.1 = 0 := congrArg Subtype.val h0
          exact (QuotientAddGroup.eq_zero_iff x.1.1).mp h0'⟩
        invFun := fun k => ⟨⟨k.1, by
          change π k.1 ∈ Lbar
          have hk0 : π k.1 = 0 := (QuotientAddGroup.eq_zero_iff k.1).mpr k.2
          rw [hk0]
          exact Lbar.zero_mem⟩, by
          ext; exact (QuotientAddGroup.eq_zero_iff k.1).mpr k.2⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
    rw [Fintype.card_congr heqv, hK_card]
  have hL_eq : Fintype.card L = Fintype.card Lbar * 2 := by
    have hq := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
    have hlag : Fintype.card L = Fintype.card (L ⧸ φ.ker) * Fintype.card φ.ker := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
    rw [hlag, Fintype.card_congr hq.toEquiv, hker_card]
  have hLbar_le : Fintype.card Lbar ≤ AddMonoid.exponent L := by
    have hQ_rk := hasRankLeTwo_quotient hG K
    have hLbar_rk := hasRankLeTwo_subgroup hQ_rk Lbar
    have h1 : Fintype.card Lbar ≤ AddMonoid.exponent Lbar := by
      have hcyc := card_cyclic_le_exponent hLbar_rk ⊤ (by
        obtain ⟨x, hx⟩ := hLbar
        refine ⟨⟨x, trivial⟩, fun y => ?_⟩
        obtain ⟨k, hk⟩ := hx y.1
        exact ⟨k, Subtype.ext hk⟩)
      have htop : Fintype.card (⊤ : AddSubgroup Lbar) = Fintype.card Lbar :=
        Fintype.card_congr AddSubgroup.topEquiv.toEquiv
      rw [← htop]
      exact (Fintype.card_congr (Equiv.refl _)).le.trans hcyc
    have hdvd : AddMonoid.exponent Lbar ∣ AddMonoid.exponent L :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun y => by
        obtain ⟨x, rfl⟩ := hφ_surj y
        rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero]
    exact h1.trans (Nat.le_of_dvd (by omega) hdvd)
  have hle : coExp L * AddMonoid.exponent L ≤ 2 * AddMonoid.exponent L := by
    rw [← hcardL, hL_eq]; omega
  change @coExp L _ (Fintype.ofFinite _) ≤ 2
  rw [coExp_congr_fintype (Fintype.ofFinite _) _]
  nlinarith

lemma card_quotient_ge_three_of_coExp_le_two {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (hco : 6 ≤ coExp G) (L : AddSubgroup G)
    [Fintype L] [Fintype (G ⧸ L)] (hLco : coExp L ≤ 2) :
    3 ≤ Fintype.card (G ⧸ L) := by
  have hL_rk := hasRankLeTwo_subgroup hG L
  obtain ⟨_, he, _, hcardG, _⟩ := rankLeTwo_params hG
  obtain ⟨_, heL, _, hcardL, _⟩ := rankLeTwo_params hL_rk
  have hexp_le : AddMonoid.exponent L ≤ AddMonoid.exponent G := by
    have hdvd : AddMonoid.exponent L ∣ AddMonoid.exponent G :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
        apply Subtype.ext
        exact AddMonoid.exponent_nsmul_eq_zero x.1
    exact Nat.le_of_dvd (by omega) hdvd
  have hlag : Fintype.card G = Fintype.card (G ⧸ L) * Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L
  have hL_le : Fintype.card L ≤ 2 * AddMonoid.exponent G := by
    rw [hcardL]
    calc coExp L * AddMonoid.exponent L ≤ 2 * AddMonoid.exponent L := Nat.mul_le_mul_right _ hLco
      _ ≤ 2 * AddMonoid.exponent G := Nat.mul_le_mul_left _ hexp_le
  have hG_ge : 6 * AddMonoid.exponent G ≤ Fintype.card G := by
    rw [hcardG]; exact Nat.mul_le_mul_right _ hco
  have : 6 * AddMonoid.exponent G ≤ Fintype.card (G ⧸ L) * (2 * AddMonoid.exponent G) := by
    rw [hlag] at hG_ge
    exact hG_ge.trans (Nat.mul_le_mul_left _ hL_le)
  nlinarith

/-- Kneser-based 4-element coset lemma: 4 nonzero generators of Q (|Q| >= 6) give >= 5 subset sums
(including 0) unless at least 3 of them lie in an order-2 subgroup of Q. -/
lemma coset_sum_four_ge_five {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (hQ : 6 ≤ Fintype.card Q) (q₁ q₂ q₃ q₄ : Q)
    (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0) (hq3 : q₃ ≠ 0) (hq4 : q₄ ≠ 0)
    (hgen : AddSubgroup.closure ({q₁, q₂, q₃, q₄} : Set Q) = ⊤) :
    5 ≤ (({0, q₁} : Finset Q) + {0, q₂} + {0, q₃} + {0, q₄}).card ∨
    ∃ H : AddSubgroup Q, Nat.card H = 2 ∧
      ((q₁ ∈ H ∧ q₂ ∈ H ∧ q₃ ∈ H) ∨ (q₁ ∈ H ∧ q₂ ∈ H ∧ q₄ ∈ H) ∨
       (q₁ ∈ H ∧ q₃ ∈ H ∧ q₄ ∈ H) ∨ (q₂ ∈ H ∧ q₃ ∈ H ∧ q₄ ∈ H)) := by
  classical
  let A1 : Finset Q := {0, q₁}
  let A2 : Finset Q := {0, q₂}
  let A3 : Finset Q := {0, q₃}
  let A4 : Finset Q := {0, q₄}
  let R : Finset Q := A1 + A2 + A3 + A4
  by_cases hR5 : 5 ≤ R.card
  · exact Or.inl hR5
  push Not at hR5
  have hA1c : A1.card = 2 := Finset.card_pair hq1.symm
  have hA2c : A2.card = 2 := Finset.card_pair hq2.symm
  have hA3c : A3.card = 2 := Finset.card_pair hq3.symm
  have hA4c : A4.card = 2 := Finset.card_pair hq4.symm
  have h0A1 : (0 : Q) ∈ A1 := by simp [A1]
  have h0A2 : (0 : Q) ∈ A2 := by simp [A2]
  have h0A3 : (0 : Q) ∈ A3 := by simp [A3]
  have h0A4 : (0 : Q) ∈ A4 := by simp [A4]
  have h0R : (0 : Q) ∈ R := by
    have h1 : (0 : Q) ∈ A1 + A2 := by rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h0A1 h0A2
    have h2 : (0 : Q) ∈ A1 + A2 + A3 := by rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h1 h0A3
    rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h2 h0A4
  have hq1R : q₁ ∈ R := by
    have h1 : q₁ ∈ A1 + A2 := by rw [← add_zero q₁]; exact Finset.add_mem_add (by simp [A1]) h0A2
    have h2 : q₁ ∈ A1 + A2 + A3 := by rw [← add_zero q₁]; exact Finset.add_mem_add h1 h0A3
    rw [← add_zero q₁]; exact Finset.add_mem_add h2 h0A4
  have hq2R : q₂ ∈ R := by
    have h1 : q₂ ∈ A1 + A2 := by rw [← zero_add q₂]; exact Finset.add_mem_add h0A1 (by simp [A2])
    have h2 : q₂ ∈ A1 + A2 + A3 := by rw [← add_zero q₂]; exact Finset.add_mem_add h1 h0A3
    rw [← add_zero q₂]; exact Finset.add_mem_add h2 h0A4
  have hq3R : q₃ ∈ R := by
    have h1 : (0 : Q) ∈ A1 + A2 := by rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h0A1 h0A2
    have h2 : q₃ ∈ A1 + A2 + A3 := by rw [← zero_add q₃]; exact Finset.add_mem_add h1 (by simp [A3])
    rw [← add_zero q₃]; exact Finset.add_mem_add h2 h0A4
  have hq4R : q₄ ∈ R := by
    have h1 : (0 : Q) ∈ A1 + A2 := by rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h0A1 h0A2
    have h2 : (0 : Q) ∈ A1 + A2 + A3 := by rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h1 h0A3
    rw [← zero_add q₄]; exact Finset.add_mem_add h2 (by simp [A4])
  -- Define stabilizer subgroup H of R
  let Kf : Finset Q := Finset.univ.filter fun g : Q => ∀ x : Q, x ∈ R ↔ x + g ∈ R
  have hKf_mem : ∀ g, g ∈ Kf ↔ ∀ x, x ∈ R ↔ x + g ∈ R := fun g => by simp [Kf]
  have h0Kf : (0 : Q) ∈ Kf := (hKf_mem 0).mpr fun x => by simp
  let H : AddSubgroup Q :=
    { carrier := (Kf : Set Q)
      zero_mem' := h0Kf
      add_mem' := fun {a b} ha hb => by
        rw [Finset.mem_coe, hKf_mem] at ha hb ⊢
        intro x; rw [← add_assoc]; exact (ha x).trans (hb (x + a))
      neg_mem' := fun {a} ha => by
        rw [Finset.mem_coe, hKf_mem] at ha ⊢
        intro x
        have h := ha (x + (-a))
        rw [neg_add_cancel_right] at h
        exact h.symm }
  have hH_card : Fintype.card H = Kf.card := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.refl _)
  have hKf_sub_R : Kf ⊆ R := fun g hg => by
    have h := ((hKf_mem g).mp hg 0).mp h0R
    simpa using h
  -- |H| divides |R| since R is a union of cosets of H
  have hH_dvd_R : Kf.card ∣ R.card := by
    have hne : (R.image Multiplicative.ofAdd).Nonempty := Finset.Nonempty.image ⟨0, h0R⟩ _
    have hst : (R.image Multiplicative.ofAdd).mulStab = Kf.image Multiplicative.ofAdd := by
      ext m
      rw [Finset.mem_mulStab hne]
      constructor
      · intro hm
        refine mem_image.mpr ⟨Multiplicative.toAdd m, (hKf_mem _).mpr fun x => ?_, rfl⟩
        constructor
        · intro hx
          have : Multiplicative.ofAdd (x + Multiplicative.toAdd m) ∈
              m • R.image Multiplicative.ofAdd := by
            rw [KneserAdd.mem_smul_image]; simpa using hx
          rw [hm] at this
          obtain ⟨w, hw, he⟩ := mem_image.mp this
          rwa [Multiplicative.ofAdd.injective he] at hw
        · intro hx
          have : Multiplicative.ofAdd (x + Multiplicative.toAdd m) ∈
              R.image Multiplicative.ofAdd := mem_image_of_mem _ hx
          rw [← hm, KneserAdd.mem_smul_image] at this
          simpa using this
      · intro hm
        obtain ⟨g, hg, rfl⟩ := mem_image.mp hm
        have hg' := (hKf_mem g).mp hg
        ext y
        rw [KneserAdd.mem_smul_image]
        constructor
        · intro hy
          have := (hg' _).mp hy
          simp only [toAdd_ofAdd, sub_add_cancel] at this
          exact mem_image.mpr ⟨_, this, ofAdd_toAdd y⟩
        · intro hy
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
          apply (hg' _).mpr
          simpa using hw
    have hd := Finset.card_mulStab_dvd_card (R.image Multiplicative.ofAdd)
    rw [hst, KneserAdd.card_image_ofMul, KneserAdd.card_image_ofMul] at hd
    exact hd
  have hKf_ne_R : Kf ≠ R := by
    intro heq
    have hHtop : H = ⊤ := by
      rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      change x ∈ Kf
      rw [heq]
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcardQ : Fintype.card Q = Kf.card := by
      rw [← hH_card, hHtop]; exact (Fintype.card_congr AddSubgroup.topEquiv.toEquiv).symm
    have := Finset.card_le_card hKf_sub_R
    omega
  have hKf_lt_R : Kf.card < R.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hKf_sub_R, hKf_ne_R⟩)
  have hKf_pos : 1 ≤ Kf.card := Finset.card_pos.mpr ⟨0, h0Kf⟩
  have hKf_cases : Kf.card = 1 ∨ (Kf.card = 2 ∧ R.card = 4) := by
    rcases hH_dvd_R with ⟨m, hm⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have : Kf.card ≤ 2 := by nlinarith
    have : Kf.card = 1 ∨ Kf.card = 2 := by omega
    rcases this with h1 | h2
    · exact Or.inl h1
    · right; exact ⟨h2, by nlinarith⟩
  rcases hKf_cases with hK1 | ⟨hK2, hR4⟩
  · -- |Kf| = 1: apply Kneser 3 times!
    exfalso
    have hKf_eq : Kf = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨h0Kf, fun g hg => ?_⟩
      by_contra hne
      have hsub : ({0, g} : Finset Q) ⊆ Kf := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne)] at this
      omega
    -- Stabilizer of any sub-sumset is a subset of Kf = {0}, hence equals {0}
    let K123 : Finset Q := Finset.univ.filter fun g : Q => ∀ x : Q, x ∈ A1 + A2 + A3 ↔ x + g ∈ A1 + A2 + A3
    let K12 : Finset Q := Finset.univ.filter fun g : Q => ∀ x : Q, x ∈ A1 + A2 ↔ x + g ∈ A1 + A2
    have hK123_sub : K123 ⊆ Kf := by
      intro g hg
      have hg' : ∀ x, x ∈ A1 + A2 + A3 ↔ x + g ∈ A1 + A2 + A3 := (mem_filter.mp hg).2
      rw [hKf_mem]; intro x
      constructor
      · intro hx
        rcases Finset.mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
        have hu' : u + g ∈ A1 + A2 + A3 := (hg' u).mp hu
        have : u + v + g = (u + g) + v := by abel
        rw [this]; exact Finset.add_mem_add hu' hv
      · intro hx
        rcases Finset.mem_add.mp hx with ⟨u, hu, v, hv, heq⟩
        have hu' : u - g ∈ A1 + A2 + A3 := by
          have := (hg' (u - g)).mpr (by simpa [sub_add_cancel] using hu)
          exact this
        have : x = (u - g) + v := by
          have h1 : x + g = u + v := heq.symm
          calc x = (x + g) - g := by abel
            _ = (u + v) - g := by rw [h1]
            _ = (u - g) + v := by abel
        rw [this]; exact Finset.add_mem_add hu' hv
    have hK12_sub : K12 ⊆ K123 := by
      intro g hg
      have hg' : ∀ x, x ∈ A1 + A2 ↔ x + g ∈ A1 + A2 := (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, fun x => ?_⟩
      constructor
      · intro hx
        rcases Finset.mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
        have : u + v + g = (u + g) + v := by abel
        rw [this]; exact Finset.add_mem_add ((hg' u).mp hu) hv
      · intro hx
        rcases Finset.mem_add.mp hx with ⟨u, hu, v, hv, heq⟩
        have hu' : u - g ∈ A1 + A2 := (hg' (u - g)).mpr (by simpa [sub_add_cancel] using hu)
        have : x = (u - g) + v := by
          have h1 : x + g = u + v := heq.symm
          calc x = (x + g) - g := by abel
            _ = (u + v) - g := by rw [h1]
            _ = (u - g) + v := by abel
        rw [this]; exact Finset.add_mem_add hu' hv
    have hK123_eq : K123 = {0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, fun x => by simp⟩,
       fun g hg => Finset.mem_singleton.mp (hKf_eq ▸ hK123_sub hg)⟩
    have hK12_eq : K12 = {0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, fun x => by simp⟩,
       fun g hg => Finset.mem_singleton.mp (hK123_eq ▸ hK12_sub hg)⟩
    have hk1 := KneserAdd.kneser_add A1 A2 K12 ⟨0, h0A1⟩ ⟨0, h0A2⟩ (fun g => by simp [K12])
    have hk2 := KneserAdd.kneser_add (A1 + A2) A3 K123
      (⟨0, by rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h0A1 h0A2⟩) ⟨0, h0A3⟩
      (fun g => by simp [K123])
    have hk3 := KneserAdd.kneser_add (A1 + A2 + A3) A4 Kf
      (⟨0, by
        have h1 : (0 : Q) ∈ A1 + A2 := by rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h0A1 h0A2
        rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h1 h0A3⟩) ⟨0, h0A4⟩ hKf_mem
    rw [hK12_eq] at hk1
    rw [hK123_eq] at hk2
    rw [hKf_eq] at hk3
    simp only [Finset.add_singleton, Finset.card_vadd_finset, Finset.card_singleton] at hk1 hk2 hk3
    change A1.card + A2.card ≤ (A1 + A2).card + 1 at hk1
    change (A1 + A2).card + A3.card ≤ (A1 + A2 + A3).card + 1 at hk2
    change (A1 + A2 + A3).card + A4.card ≤ R.card + 1 at hk3
    omega
  · -- |H| = 2 and |R| = 4: at most one of q₁, q₂, q₃, q₄ lies outside H!
    right
    have hH2 : Nat.card H = 2 := by
      rw [Nat.card_eq_fintype_card]; exact hH_card.trans hK2
    refine ⟨H, hH2, ?_⟩
    -- Prove no two distinct indices among {1,2,3,4} can both lie outside H
    have hno_pair : ∀ u v : Q, u ∈ R → v ∈ R → u + v ∈ R → u ∉ H → v ∉ H → False := by
      intro u v hu hv huv huH hvH
      have huKf : u ∉ Kf := huH
      have hvKf : v ∉ Kf := hvH
      have hdisj : Disjoint Kf (u +ᵥ Kf) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_vadd_finset.mp hz2 with ⟨w, hw, rfl⟩
        have : u = (u +ᵥ w) - w := by simp [vadd_eq_add]
        exact huH (this ▸ H.sub_mem hz1 hw)
      have hsub_R : Kf ∪ (u +ᵥ Kf) ⊆ R := by
        intro z hz
        rcases mem_union.mp hz with hz1 | hz2
        · exact hKf_sub_R hz1
        · rcases Finset.mem_vadd_finset.mp hz2 with ⟨w, hw, rfl⟩
          rw [vadd_eq_add]
          exact ((hKf_mem w).mp hw u).mp hu
      have hReq : R = Kf ∪ (u +ᵥ Kf) :=
        (Finset.eq_of_subset_of_card_le hsub_R (by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_vadd_finset, hK2, hR4])).symm
      have hv_in : v ∈ u +ᵥ Kf := by
        rw [hReq] at hv
        rcases mem_union.mp hv with hv1 | hv2
        · exact absurd hv1 hvKf
        · exact hv2
      rcases Finset.mem_vadd_finset.mp hv_in with ⟨w, hw, rfl⟩
      -- u + v = u + (u + w) ∈ R = Kf ∪ (u +ᵥ Kf)
      rw [hReq] at huv
      have h2u_mem : u + u ∈ Kf := by
        rcases mem_union.mp huv with h1 | h2
        · have hsub : u + u = (u + (u +ᵥ w)) - w := by simp [vadd_eq_add]; abel
          exact hsub ▸ H.sub_mem h1 hw
        · exfalso
          rcases Finset.mem_vadd_finset.mp h2 with ⟨w', hw', hEq⟩
          have hu_eq : u = w' - w := by
            have : u + (u + w) = u + w' := by simpa [vadd_eq_add] using hEq.symm
            have h1 := add_left_cancel this
            calc u = (u + w) - w := by abel
              _ = w' - w := by rw [h1]
          exact huH (hu_eq ▸ H.sub_mem hw' hw)
      -- Now R = Kf ∪ (u +ᵥ Kf) is closed under addition, hence a subgroup containing q₁..q₄!
      let Rsub : AddSubgroup Q :=
        { carrier := (R : Set Q)
          zero_mem' := h0R
          add_mem' := fun {a b} ha hb => by
            change a ∈ R at ha; change b ∈ R at hb; change a + b ∈ R
            rw [hReq] at ha hb ⊢
            rcases mem_union.mp ha with ha1 | ha2 <;> rcases mem_union.mp hb with hb1 | hb2
            · exact mem_union_left _ (H.add_mem ha1 hb1)
            · rcases Finset.mem_vadd_finset.mp hb2 with ⟨wb, hwb, rfl⟩
              refine mem_union_right _ (Finset.mem_vadd_finset.mpr ⟨a + wb, H.add_mem ha1 hwb, ?_⟩)
              simp [vadd_eq_add]; abel
            · rcases Finset.mem_vadd_finset.mp ha2 with ⟨wa, hwa, rfl⟩
              refine mem_union_right _ (Finset.mem_vadd_finset.mpr ⟨wa + b, H.add_mem hwa hb1, ?_⟩)
              simp [vadd_eq_add]; abel
            · rcases Finset.mem_vadd_finset.mp ha2 with ⟨wa, hwa, rfl⟩
              rcases Finset.mem_vadd_finset.mp hb2 with ⟨wb, hwb, rfl⟩
              have heq : (u +ᵥ wa) + (u +ᵥ wb) = (u + u) + (wa + wb) := by simp [vadd_eq_add]; abel
              rw [heq]
              exact mem_union_left _ (H.add_mem h2u_mem (H.add_mem hwa hwb))
          neg_mem' := fun {a} ha => by
            change a ∈ R at ha; change -a ∈ R
            rw [hReq] at ha ⊢
            rcases mem_union.mp ha with ha1 | ha2
            · exact mem_union_left _ (H.neg_mem ha1)
            · rcases Finset.mem_vadd_finset.mp ha2 with ⟨wa, hwa, rfl⟩
              refine mem_union_right _ (Finset.mem_vadd_finset.mpr ⟨-(u + u) - wa,
                H.sub_mem (H.neg_mem h2u_mem) hwa, ?_⟩)
              simp [vadd_eq_add]; abel }
      have hRtop : Rsub = ⊤ := by
        rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        change x ∈ R
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcardQ : Fintype.card Q = R.card := by
        have h1 : Fintype.card Rsub = R.card := by rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.refl _)
        rw [← h1, hRtop]; exact (Fintype.card_congr AddSubgroup.topEquiv.toEquiv).symm
      omega
    have h12 : q₁ + q₂ ∈ R := by
      have h1 : q₁ + q₂ ∈ A1 + A2 := Finset.add_mem_add (by simp [A1]) (by simp [A2])
      have h2 : q₁ + q₂ ∈ A1 + A2 + A3 := by rw [← add_zero (q₁ + q₂)]; exact Finset.add_mem_add h1 h0A3
      rw [← add_zero (q₁ + q₂)]; exact Finset.add_mem_add h2 h0A4
    have h13 : q₁ + q₃ ∈ R := by
      have h1 : q₁ ∈ A1 + A2 := by rw [← add_zero q₁]; exact Finset.add_mem_add (by simp [A1]) h0A2
      have h2 : q₁ + q₃ ∈ A1 + A2 + A3 := Finset.add_mem_add h1 (by simp [A3])
      rw [← add_zero (q₁ + q₃)]; exact Finset.add_mem_add h2 h0A4
    have h14 : q₁ + q₄ ∈ R := by
      have h1 : q₁ ∈ A1 + A2 := by rw [← add_zero q₁]; exact Finset.add_mem_add (by simp [A1]) h0A2
      have h2 : q₁ ∈ A1 + A2 + A3 := by rw [← add_zero q₁]; exact Finset.add_mem_add h1 h0A3
      exact Finset.add_mem_add h2 (by simp [A4])
    have h23 : q₂ + q₃ ∈ R := by
      have h1 : q₂ ∈ A1 + A2 := by rw [← zero_add q₂]; exact Finset.add_mem_add h0A1 (by simp [A2])
      have h2 : q₂ + q₃ ∈ A1 + A2 + A3 := Finset.add_mem_add h1 (by simp [A3])
      rw [← add_zero (q₂ + q₃)]; exact Finset.add_mem_add h2 h0A4
    have h24 : q₂ + q₄ ∈ R := by
      have h1 : q₂ ∈ A1 + A2 := by rw [← zero_add q₂]; exact Finset.add_mem_add h0A1 (by simp [A2])
      have h2 : q₂ ∈ A1 + A2 + A3 := by rw [← add_zero q₂]; exact Finset.add_mem_add h1 h0A3
      exact Finset.add_mem_add h2 (by simp [A4])
    have h34 : q₃ + q₄ ∈ R := by
      have h1 : (0 : Q) ∈ A1 + A2 := by rw [← add_zero (0 : Q)]; exact Finset.add_mem_add h0A1 h0A2
      have h2 : q₃ ∈ A1 + A2 + A3 := by rw [← zero_add q₃]; exact Finset.add_mem_add h1 (by simp [A3])
      exact Finset.add_mem_add h2 (by simp [A4])
    by_cases h1 : q₁ ∈ H
    · by_cases h2 : q₂ ∈ H
      · by_cases h3 : q₃ ∈ H
        · exact Or.inl ⟨h1, h2, h3⟩
        · by_cases h4 : q₄ ∈ H
          · exact Or.inr (Or.inl ⟨h1, h2, h4⟩)
          · exact absurd (hno_pair q₃ q₄ hq3R hq4R h34 h3 h4) id
      · by_cases h3 : q₃ ∈ H
        · by_cases h4 : q₄ ∈ H
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h3, h4⟩))
          · exact absurd (hno_pair q₂ q₄ hq2R hq4R h24 h2 h4) id
        · exact absurd (hno_pair q₂ q₃ hq2R hq3R h23 h2 h3) id
    · by_cases h2 : q₂ ∈ H
      · by_cases h3 : q₃ ∈ H
        · by_cases h4 : q₄ ∈ H
          · exact Or.inr (Or.inr (Or.inr ⟨h2, h3, h4⟩))
          · exact absurd (hno_pair q₁ q₄ hq1R hq4R h14 h1 h4) id
        · exact absurd (hno_pair q₁ q₃ hq1R hq3R h13 h1 h3) id
      · exact absurd (hno_pair q₁ q₂ hq1R hq2R h12 h1 h2) id

/-! ### Section 8: Detailed boundary decomposition for B = G \ A -/

lemma boundary_compl_decomp {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (hm : 1 ≤ m) (X Y A : Finset G)
    (h0 : 0 ∉ X) (hgen : AddSubgroup.closure (X : Set G) = ⊤) (hYX : Y ⊆ X)
    (hbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ m)
    (H : AddSubgroup G) [Fintype H] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    (hH_def : H = AddSubgroup.closure (Y : Set G))
    (hH_card : m + 1 ≤ Fintype.card H)
    (hQ_card : m + 1 ≤ Fintype.card (G ⧸ H))
    (hA_big : m * m < A.card) :
    let B := Finset.univ \ A
    let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
    let f : G ⧸ H → ℕ := fun g => (B.filter fun a => π a = g).card
    let supp := Finset.univ.filter fun g : G ⧸ H => 0 < f g
    let YH : Finset H := Finset.univ.filter fun h : H => h.1 ∈ Y
    B.card ≤ m * m ∧ supp.card ≤ m ∧ (∀ g : G ⧸ H, f g ≤ m) ∧
    (∀ g ∈ supp, YH.card ≤ ∑ y ∈ YH, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card) := by
  classical
  let B : Finset G := Finset.univ \ A
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  have hπ_zero : ∀ h : H, π h.1 = 0 := fun h => (QuotientAddGroup.eq_zero_iff h.1).mpr h.2
  have hB_bd : ∀ x ∈ X, ((x +ᵥ B) \ B).card ≤ m := fun x hx => by
    rw [card_vadd_sdiff_compl]; exact hbd x hx
  -- Prove oscillation bound on A (and hence on B) using Z = (X.image π).erase 0
  let fA : G ⧸ H → ℕ := fun g => (A.filter fun a => π a = g).card
  let fB : G ⧸ H → ℕ := fun g => (B.filter fun a => π a = g).card
  let Z : Finset (G ⧸ H) := (X.image π).erase 0
  have hZ0 : (0 : G ⧸ H) ∉ Z := Finset.notMem_erase _ _
  have hZgen : AddSubgroup.closure (Z : Set (G ⧸ H)) = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    have hx : x ∈ AddSubgroup.closure (X : Set G) := hgen ▸ trivial
    have hmap : (AddSubgroup.closure (X : Set G)).map π ≤ AddSubgroup.closure (Z : Set (G ⧸ H)) := by
      rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨w, hw, rfl⟩
      by_cases h0w : π w = 0
      · rw [h0w]; exact AddSubgroup.zero_mem _
      · exact AddSubgroup.subset_closure (mem_erase.mpr ⟨h0w, mem_image.mpr ⟨w, hw, rfl⟩⟩)
    exact hmap ⟨x, hx, rfl⟩
  have hZne : Z.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : (⊤ : AddSubgroup (G ⧸ H)) = ⊥ := by
      rw [← hZgen, hemp, Finset.coe_empty, AddSubgroup.closure_empty]
    have hle1 : Fintype.card (G ⧸ H) ≤ 1 := by
      have : Subsingleton (G ⧸ H) := ⟨fun x y => by
        have hx : x ∈ (⊥ : AddSubgroup (G ⧸ H)) := htop ▸ trivial
        have hy : y ∈ (⊥ : AddSubgroup (G ⧸ H)) := htop ▸ trivial
        rw [AddSubgroup.mem_bot] at hx hy; rw [hx, hy]⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  have hcoset_card : ∀ g : G ⧸ H, (Finset.univ.filter fun a : G => π a = g).card = Fintype.card H := by
    intro g
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective H g
    symm
    refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
    · intro h _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [map_add, hπ_zero h, add_zero]
    · intro h₁ _ h₂ _ heq; exact Subtype.ext (add_left_cancel heq)
    · intro a ha
      have haπ : π a = π r := (mem_filter.mp ha).2
      have hsub : a - r ∈ H := by
        rw [← QuotientAddGroup.eq_zero_iff]; change π (a - r) = 0; rw [map_sub, haπ, sub_self]
      exact ⟨⟨a - r, hsub⟩, mem_univ _, add_sub_cancel r a⟩
  have hf_sum : ∀ g : G ⧸ H, fB g + fA g = Fintype.card H := by
    intro g
    have hdisj : Disjoint (B.filter fun a => π a = g) (A.filter fun a => π a = g) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    have hunion : (B.filter fun a => π a = g) ∪ (A.filter fun a => π a = g) =
        Finset.univ.filter fun a : G => π a = g := by
      ext a; simp only [mem_union, mem_filter, B, mem_sdiff, mem_univ, true_and]; tauto
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcoset_card g] at hc
    exact hc.symm
  -- Oscillation bound on fA: max fA - min fA <= m
  have hQ_ne : (Finset.univ : Finset (G ⧸ H)).Nonempty := ⟨0, mem_univ 0⟩
  obtain ⟨g_min, _, hg_min⟩ := Finset.exists_min_image Finset.univ fA hQ_ne
  obtain ⟨g_max, _, hg_max⟩ := Finset.exists_max_image Finset.univ fA hQ_ne
  have hosc_mul : (fA g_max - fA g_min) * Z.card ≤ m * Z.card := by
    have h28 := sum_natSub_ge Z hZ0 hZgen fA g_min g_max
    refine h28.trans ?_
    calc ∑ z ∈ Z, ∑ g : G ⧸ H, (fA (g + z) - fA g)
        ≤ ∑ _z ∈ Z, m := by
          apply Finset.sum_le_sum
          intro z hz
          rcases mem_image.mp (Finset.mem_of_mem_erase hz) with ⟨x, hxX, rfl⟩
          have hper : ∀ g : G ⧸ H, fA (g + π x) - fA g ≤
              ((((-x) +ᵥ A) \ A).filter fun a => π a = g).card := by
            intro g
            have hshift : fA (g + π x) = (((-x) +ᵥ A).filter fun a => π a = g).card := by
              refine Finset.card_bij (fun a _ => (-x) + a) ?_ ?_ ?_
              · intro a ha
                rcases mem_filter.mp ha with ⟨haA, haπ⟩
                refine mem_filter.mpr ⟨Finset.mem_vadd_finset.mpr ⟨a, haA, rfl⟩, ?_⟩
                rw [map_add, map_neg, haπ]; abel
              · intro a₁ _ a₂ _ heq; exact add_left_cancel heq
              · intro b hb
                rcases mem_filter.mp hb with ⟨hbv, hbπ⟩
                rcases Finset.mem_vadd_finset.mp hbv with ⟨a, haA, rfl⟩
                refine ⟨a, mem_filter.mpr ⟨haA, ?_⟩, rfl⟩
                have : π (-x) + π a = g := by simpa [vadd_eq_add, map_add] using hbπ
                rw [map_neg] at this
                calc π a = (π a + (-π x)) + π x := by abel
                  _ = (-π x + π a) + π x := by abel
                  _ = g + π x := by rw [this]
            rw [hshift]
            have hcard_le : (((-x) +ᵥ A).filter fun a => π a = g).card -
                (A.filter fun a => π a = g).card ≤
                ((((-x) +ᵥ A).filter fun a => π a = g) \ (A.filter fun a => π a = g)).card :=
              Finset.le_card_sdiff _ _
            have hsdiff_eq : (((-x) +ᵥ A).filter fun a => π a = g) \ (A.filter fun a => π a = g) =
                ((((-x) +ᵥ A) \ A).filter fun a => π a = g) := by
              ext a; simp only [mem_sdiff, mem_filter]; tauto
            rwa [hsdiff_eq] at hcard_le
          calc ∑ g : G ⧸ H, (fA (g + π x) - fA g)
              ≤ ∑ g : G ⧸ H, ((((-x) +ᵥ A) \ A).filter fun a => π a = g).card :=
                Finset.sum_le_sum fun g _ => hper g
            _ = (((-x) +ᵥ A) \ A).card :=
                (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
            _ = ((x +ᵥ A) \ A).card := (card_vadd_sdiff_neg_eq A x).symm
            _ ≤ m := hbd x hxX
      _ = m * Z.card := by simp [mul_comm]
  have hosc_A : fA g_max - fA g_min ≤ m := Nat.le_of_mul_le_mul_right hosc_mul hZne.card_pos
  have hB_osc : ∀ g₁ g₂ : G ⧸ H, fB g₁ - fB g₂ ≤ m := by
    intro g₁ g₂
    have h1 := hf_sum g₁; have h2 := hf_sum g₂
    have h3 := hg_min g₁ (mem_univ g₁); have h4 := hg_max g₁ (mem_univ g₁)
    have h5 := hg_min g₂ (mem_univ g₂); have h6 := hg_max g₂ (mem_univ g₂)
    omega
  -- Also fA g_min > 0 (else fA g <= m for all g, so A.card <= m * m, contradicting hA_big!)
  let YH : Finset H := Finset.univ.filter fun h : H => h.1 ∈ Y
  have hYH_0 : (0 : H) ∉ YH := fun hmem => h0 (hYX (mem_filter.mp hmem).2)
  have hYH_gen : AddSubgroup.closure (YH : Set H) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hx' : x ∈ AddSubgroup.closure (Y : Set G) := hH_def ▸ hx
    have hmap : (AddSubgroup.closure (YH : Set H)).map H.subtype = AddSubgroup.closure (Y : Set G) := by
      rw [AddMonoidHom.map_closure]; congr 1; ext z
      simp only [Set.mem_image, Finset.mem_coe, YH, mem_filter, mem_univ, true_and, AddSubgroup.coe_subtype]
      constructor
      · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
      · intro hz; exact ⟨⟨z, hH_def ▸ AddSubgroup.subset_closure hz⟩, hz, rfl⟩
    rw [← hmap] at hx'
    rcases hx' with ⟨⟨w, hw⟩, hw_mem, hwx⟩
    have : (⟨w, hw⟩ : H) = ⟨x, hx⟩ := Subtype.ext hwx
    exact this ▸ hw_mem
  have hYH_ne : YH.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : (⊤ : AddSubgroup H) = ⊥ := by
      rw [← hYH_gen, hemp, Finset.coe_empty, AddSubgroup.closure_empty]
    have hle1 : Fintype.card H ≤ 1 := by
      have : Subsingleton H := ⟨fun x y => by
        have hx : x ∈ (⊥ : AddSubgroup H) := htop ▸ trivial
        have hy : y ∈ (⊥ : AddSubgroup H) := htop ▸ trivial
        rw [AddSubgroup.mem_bot] at hx hy; rw [hx, hy]⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  have hB_lt : ∀ g : G ⧸ H, fB g < Fintype.card H := by
    intro g
    have h1 := hf_sum g
    by_contra hge
    have hfA_zero : fA g = 0 := by omega
    have hfA_min0 : fA g_min = 0 := by have := hg_min g (mem_univ g); omega
    -- Every coset has fA g' <= m < |H|, so apply Lemma 2.7 to A to get A.card <= m * m!
    let suppA := Finset.univ.filter fun g' : G ⧸ H => 0 < fA g'
    have hperA : ∀ g' ∈ suppA, YH.card ≤ ∑ y ∈ YH, (((y.1 +ᵥ A) \ A).filter fun a => π a = g').card := by
      intro g' hg'
      have hpos : 0 < fA g' := (mem_filter.mp hg').2
      have hlt : fA g' < Fintype.card H := by have := hg_max g' (mem_univ g'); omega
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective H g'
      let Ag : Finset H := Finset.univ.filter fun h : H => r + h.1 ∈ A
      have hAg_card : Ag.card = fA (π r) := by
        refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
        · intro h hh; refine mem_filter.mpr ⟨(mem_filter.mp hh).2, ?_⟩
          rw [map_add, hπ_zero h, add_zero]
        · intro h₁ _ h₂ _ heq; exact Subtype.ext (add_left_cancel heq)
        · intro a ha; rcases mem_filter.mp ha with ⟨haA, haπ⟩
          have hsub : a - r ∈ H := by
            rw [← QuotientAddGroup.eq_zero_iff]; change π (a - r) = 0; rw [map_sub, haπ, sub_self]
          exact ⟨⟨a - r, hsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [add_sub_cancel] using haA⟩, add_sub_cancel r a⟩
      have h27 := sum_card_vadd_sdiff_ge YH Ag hYH_0 hYH_gen (Finset.card_pos.mp (hAg_card ▸ hpos)) (fun heq => by
        have : Ag.card = Fintype.card H := by rw [heq, Finset.card_univ]
        change fA (π r) < Fintype.card H at hlt
        omega)
      refine h27.trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
      refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
      · intro h hh
        rcases mem_sdiff.mp hh with ⟨h1, h2⟩
        rcases Finset.mem_vadd_finset.mp h1 with ⟨w, hw, rfl⟩
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨r + w.1, (mem_filter.mp hw).2, by
          simp only [vadd_eq_add, AddSubgroup.coe_add]; abel⟩, fun hm => h2 (mem_filter.mpr ⟨mem_univ _, hm⟩)⟩, ?_⟩
        change π (r + (y +ᵥ w).1) = π r; rw [map_add, hπ_zero (y +ᵥ w), add_zero]
      · intro h₁ _ h₂ _ heq; exact Subtype.ext (add_left_cancel heq)
      · intro a ha
        rcases mem_filter.mp ha with ⟨ha_diff, haπ⟩
        rcases mem_sdiff.mp ha_diff with ⟨ha1, ha2⟩
        rcases Finset.mem_vadd_finset.mp ha1 with ⟨b, hbA, rfl⟩
        have hsub : (y.1 +ᵥ b) - r ∈ H := by
          rw [← QuotientAddGroup.eq_zero_iff]; change π ((y.1 +ᵥ b) - r) = 0; rw [map_sub, haπ, sub_self]
        have hbsub : b - r ∈ H := by
          have : b - r = ((y.1 +ᵥ b) - r) - y.1 := by simp [vadd_eq_add]; abel
          rw [this]; exact H.sub_mem hsub y.2
        refine ⟨⟨(y.1 +ᵥ b) - r, hsub⟩, mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr
          ⟨⟨b - r, hbsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [add_sub_cancel] using hbA⟩,
            Subtype.ext (by simp only [vadd_eq_add, AddSubgroup.coe_add]; abel)⟩,
          fun hm => ha2 (by have h := (mem_filter.mp hm).2; rwa [add_sub_cancel] at h)⟩, add_sub_cancel r _⟩
    have hsuppA_mul : suppA.card * YH.card ≤ m * YH.card := by
      calc suppA.card * YH.card = ∑ _g ∈ suppA, YH.card := by simp
        _ ≤ ∑ g ∈ suppA, ∑ y ∈ YH, (((y.1 +ᵥ A) \ A).filter fun a => π a = g).card := Finset.sum_le_sum hperA
        _ = ∑ y ∈ YH, ∑ g ∈ suppA, (((y.1 +ᵥ A) \ A).filter fun a => π a = g).card := Finset.sum_comm
        _ ≤ ∑ y ∈ YH, ∑ g : G ⧸ H, (((y.1 +ᵥ A) \ A).filter fun a => π a = g).card :=
            Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset (Finset.subset_univ suppA)
        _ = ∑ y ∈ YH, ((y.1 +ᵥ A) \ A).card :=
            Finset.sum_congr rfl fun y _ => (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
        _ ≤ ∑ _y ∈ YH, m := Finset.sum_le_sum fun y hy => hbd y.1 (hYX (mem_filter.mp hy).2)
        _ = m * YH.card := by simp [mul_comm]
    have hsuppA_le : suppA.card ≤ m := Nat.le_of_mul_le_mul_right hsuppA_mul hYH_ne.card_pos
    have hA_le : A.card ≤ m * m := by
      calc A.card = ∑ g' : G ⧸ H, fA g' := Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
        _ = ∑ g' ∈ suppA, fA g' := by
            symm; apply Finset.sum_subset (Finset.subset_univ suppA)
            intro g' _ hgn; simp only [suppA, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hgn; exact hgn
        _ ≤ ∑ _g' ∈ suppA, m := Finset.sum_le_sum fun g' _ => by have := hg_max g' (mem_univ g'); omega
        _ = suppA.card * m := by simp
        _ ≤ m * m := Nat.mul_le_mul_right m hsuppA_le
    omega
  -- Now prove the per-coset lower bound on B
  let supp := Finset.univ.filter fun g : G ⧸ H => 0 < fB g
  have hper_g : ∀ g ∈ supp, YH.card ≤ ∑ y ∈ YH, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card := by
    intro g hg
    have hpos : 0 < fB g := (mem_filter.mp hg).2
    have hlt : fB g < Fintype.card H := hB_lt g
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective H g
    let Bg : Finset H := Finset.univ.filter fun h : H => r + h.1 ∈ B
    have hBg_card : Bg.card = fB (π r) := by
      refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
      · intro h hh; refine mem_filter.mpr ⟨(mem_filter.mp hh).2, ?_⟩; rw [map_add, hπ_zero h, add_zero]
      · intro h₁ _ h₂ _ heq; exact Subtype.ext (add_left_cancel heq)
      · intro a ha; rcases mem_filter.mp ha with ⟨haB, haπ⟩
        have hsub : a - r ∈ H := by
          rw [← QuotientAddGroup.eq_zero_iff]; change π (a - r) = 0; rw [map_sub, haπ, sub_self]
        exact ⟨⟨a - r, hsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [add_sub_cancel] using haB⟩, add_sub_cancel r a⟩
    have h27 := sum_card_vadd_sdiff_ge YH Bg hYH_0 hYH_gen (Finset.card_pos.mp (hBg_card ▸ hpos)) (fun heq => by
      have : Bg.card = Fintype.card H := by rw [heq, Finset.card_univ]
      change fB (π r) < Fintype.card H at hlt
      omega)
    refine h27.trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
    refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
    · intro h hh
      rcases mem_sdiff.mp hh with ⟨h1, h2⟩
      rcases Finset.mem_vadd_finset.mp h1 with ⟨w, hw, rfl⟩
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨r + w.1, (mem_filter.mp hw).2, by
        simp only [vadd_eq_add, AddSubgroup.coe_add]; abel⟩, fun hm => h2 (mem_filter.mpr ⟨mem_univ _, hm⟩)⟩, ?_⟩
      change π (r + (y +ᵥ w).1) = π r; rw [map_add, hπ_zero (y +ᵥ w), add_zero]
    · intro h₁ _ h₂ _ heq; exact Subtype.ext (add_left_cancel heq)
    · intro a ha
      rcases mem_filter.mp ha with ⟨ha_diff, haπ⟩
      rcases mem_sdiff.mp ha_diff with ⟨ha1, ha2⟩
      rcases Finset.mem_vadd_finset.mp ha1 with ⟨b, hbB, rfl⟩
      have hsub : (y.1 +ᵥ b) - r ∈ H := by
        rw [← QuotientAddGroup.eq_zero_iff]; change π ((y.1 +ᵥ b) - r) = 0; rw [map_sub, haπ, sub_self]
      have hbsub : b - r ∈ H := by
        have : b - r = ((y.1 +ᵥ b) - r) - y.1 := by simp [vadd_eq_add]; abel
        rw [this]; exact H.sub_mem hsub y.2
      refine ⟨⟨(y.1 +ᵥ b) - r, hsub⟩, mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr
        ⟨⟨b - r, hbsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [add_sub_cancel] using hbB⟩,
          Subtype.ext (by simp only [vadd_eq_add, AddSubgroup.coe_add]; abel)⟩,
        fun hm => ha2 (by have h := (mem_filter.mp hm).2; rwa [add_sub_cancel] at h)⟩, add_sub_cancel r _⟩
  have hsupp_mul : supp.card * YH.card ≤ m * YH.card := by
    calc supp.card * YH.card = ∑ _g ∈ supp, YH.card := by simp
      _ ≤ ∑ g ∈ supp, ∑ y ∈ YH, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card := Finset.sum_le_sum hper_g
      _ = ∑ y ∈ YH, ∑ g ∈ supp, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card := Finset.sum_comm
      _ ≤ ∑ y ∈ YH, ∑ g : G ⧸ H, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset (Finset.subset_univ supp)
      _ = ∑ y ∈ YH, ((y.1 +ᵥ B) \ B).card :=
          Finset.sum_congr rfl fun y _ => (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
      _ ≤ ∑ _y ∈ YH, m := Finset.sum_le_sum fun y hy => hB_bd y.1 (hYX (mem_filter.mp hy).2)
      _ = m * YH.card := by simp [mul_comm]
  have hsupp_le : supp.card ≤ m := Nat.le_of_mul_le_mul_right hsupp_mul hYH_ne.card_pos
  have hex0 : ∃ g₀ : G ⧸ H, fB g₀ = 0 := by
    by_contra hall; push Not at hall
    have : supp = Finset.univ := by ext g; simp only [supp, mem_filter, mem_univ, true_and, iff_true]; exact Nat.pos_of_ne_zero (hall g)
    have : supp.card = Fintype.card (G ⧸ H) := by rw [this, Finset.card_univ]
    omega
  rcases hex0 with ⟨g₀, hg₀⟩
  have hfB_le : ∀ g : G ⧸ H, fB g ≤ m := fun g => by have := hB_osc g g₀; omega
  have hB_card_le : B.card ≤ m * m := by
    calc B.card = ∑ g : G ⧸ H, fB g := Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ = ∑ g ∈ supp, fB g := by
          symm; apply Finset.sum_subset (Finset.subset_univ supp)
          intro g _ hgn; simp only [supp, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hgn; exact hgn
      _ ≤ ∑ _g ∈ supp, m := Finset.sum_le_sum fun g _ => hfB_le g
      _ = supp.card * m := by simp
      _ ≤ m * m := Nat.mul_le_mul_right m hsupp_le
  exact ⟨hB_card_le, hsupp_le, hfB_le, hper_g⟩

/-- For a zero-free sequence of length D(G) - 2, B \ {0} (where B = G \ subseqSums a) is sum-free. -/
lemma compl_sumFree_of_len_eq_dav_sub_two {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : HasRankLeTwo G) {L : ℕ} (hL : L = coExp G + AddMonoid.exponent G - 3)
    (a : Fin L → G) (h0 : 0 ∉ subseqSums a) :
    ∀ b₁ b₂ : G, b₁ ∈ (Finset.univ \ subseqSums a).erase 0 →
      b₂ ∈ (Finset.univ \ subseqSums a).erase 0 →
      b₁ + b₂ ∉ (Finset.univ \ subseqSums a).erase 0 := by
  intro b₁ b₂ hb1 hb2 hsum
  have hb1_nz : b₁ ≠ 0 := Finset.ne_of_mem_erase hb1
  have hb1_nA : b₁ ∉ subseqSums a := (mem_sdiff.mp (Finset.mem_of_mem_erase hb1)).2
  have hb2_nz : b₂ ≠ 0 := Finset.ne_of_mem_erase hb2
  have hb2_nA : b₂ ∉ subseqSums a := (mem_sdiff.mp (Finset.mem_of_mem_erase hb2)).2
  have hsum_nz : b₁ + b₂ ≠ 0 := Finset.ne_of_mem_erase hsum
  have hsum_nA : b₁ + b₂ ∉ subseqSums a := (mem_sdiff.mp (Finset.mem_of_mem_erase hsum)).2
  let a1 : Fin (L + 1) → G := Fin.snoc (α := fun _ => G) a (-b₁)
  have h01 : 0 ∉ subseqSums a1 := zero_notMem_subseqSums_snoc a b₁ h0 hb1_nz hb1_nA
  have hb2_nA1 : b₂ ∉ subseqSums a1 := by
    intro hm
    rcases (mem_subseqSums_iff a1 _).mp hm with ⟨I, hIne, hIsum⟩
    let J : Finset (Fin L) := Finset.univ.filter fun j : Fin L => j.castSucc ∈ I
    by_cases hlast : Fin.last L ∈ I
    · have hIeq : I = insert (Fin.last L) (J.image Fin.castSucc) := by
        ext i; simp only [mem_insert, mem_image, J, mem_filter, mem_univ, true_and]
        refine Fin.lastCases ?_ ?_ i
        · simp [hlast]
        · intro j; simp [Fin.castSucc_ne_last]
      have hnot : Fin.last L ∉ J.image Fin.castSucc := by
        simp only [mem_image, not_exists, not_and]
        intro j _; exact Fin.castSucc_ne_last j
      have hsplit : ∑ i ∈ I, a1 i = (-b₁) + ∑ j ∈ J, a j := by
        rw [hIeq, Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
        simp [a1]
      rw [hsplit] at hIsum
      by_cases hJne : J.Nonempty
      · apply hsum_nA
        refine (mem_subseqSums_iff a _).mpr ⟨J, hJne, ?_⟩
        calc ∑ j ∈ J, a j = b₁ + ((-b₁) + ∑ j ∈ J, a j) := by abel
          _ = b₁ + b₂ := by rw [hIsum]
      · rw [Finset.not_nonempty_iff_eq_empty] at hJne
        rw [hJne, Finset.sum_empty, add_zero] at hIsum
        apply hsum_nz
        calc b₁ + b₂ = b₁ + (-b₁) := by rw [← hIsum]
          _ = 0 := by abel
    · have hIeq : I = J.image Fin.castSucc := by
        ext i; simp only [mem_image, J, mem_filter, mem_univ, true_and]
        refine Fin.lastCases ?_ ?_ i
        · simp [hlast]
        · intro j; simp
      have hJne : J.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.image_empty] at hIeq
        exact hIne.ne_empty hIeq
      apply hb2_nA
      refine (mem_subseqSums_iff a _).mpr ⟨J, hJne, ?_⟩
      rw [hIeq, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)] at hIsum
      simpa [a1] using hIsum
  have h02 := zero_notMem_subseqSums_snoc a1 b₂ h01 hb2_nz hb2_nA1
  have hdav := davenport_rankLeTwo hG (Fin.snoc (α := fun _ => G) a1 (-b₂)) h02
  obtain ⟨hd, he, _, _, _⟩ := rankLeTwo_params hG
  omega

/-- Sum-free complement bound: with Y = {x₀}, |H| >= 5, |G / H| >= 5, and B \ {0} sum-free, |B| <= 13. -/
lemma sumFree_complement_le_13 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X A : Finset G) (x₀ : G) (hx₀X : x₀ ∈ X)
    (h0X : 0 ∉ X) (hgen : AddSubgroup.closure (X : Set G) = ⊤)
    (hbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 4)
    (h0nA : (0 : G) ∉ A) (hx₀A : x₀ ∈ A) (hA_big : 16 < A.card)
    [Fintype (AddSubgroup.closure ({x₀} : Set G))]
    [Fintype (G ⧸ AddSubgroup.closure ({x₀} : Set G))]
    (hH_card : 5 ≤ Fintype.card (AddSubgroup.closure ({x₀} : Set G)))
    (hQ_card : 5 ≤ Fintype.card (G ⧸ AddSubgroup.closure ({x₀} : Set G)))
    (hsf : ∀ b₁ b₂ : G, b₁ ∈ (Finset.univ \ A).erase 0 →
      b₂ ∈ (Finset.univ \ A).erase 0 → b₁ + b₂ ∉ (Finset.univ \ A).erase 0) :
    (Finset.univ \ A).card ≤ 13 := by
  classical
  let H := AddSubgroup.closure ({x₀} : Set G)
  let B := Finset.univ \ A
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let f : G ⧸ H → ℕ := fun g => (B.filter fun a => π a = g).card
  let supp := Finset.univ.filter fun g : G ⧸ H => 0 < f g
  let YH : Finset H := Finset.univ.filter fun h : H => h.1 ∈ ({x₀} : Finset G)
  have hYX : ({x₀} : Finset G) ⊆ X := Finset.singleton_subset_iff.mpr hx₀X
  obtain ⟨hB_le16, hsupp_le4, hf_le4, hper_g⟩ :=
    boundary_compl_decomp 4 (by omega) X {x₀} A h0X hgen hYX hbd H (by simp [H]) hH_card hQ_card hA_big
  dsimp only at hB_le16 hsupp_le4 hf_le4 hper_g
  change supp.card ≤ 4 at hsupp_le4
  change ∀ g : G ⧸ H, f g ≤ 4 at hf_le4
  change ∀ g ∈ supp, YH.card ≤ ∑ y ∈ YH, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card at hper_g
  have hB_sum : B.card = ∑ g ∈ supp, f g := by
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => mem_univ _)]
    symm; apply Finset.sum_subset (Finset.subset_univ supp)
    intro g _ hgn
    simp only [supp, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hgn; exact hgn
  by_cases hsupp3 : supp.card ≤ 3
  · calc B.card = ∑ g ∈ supp, f g := hB_sum
      _ ≤ ∑ _g ∈ supp, 4 := Finset.sum_le_sum fun g _ => hf_le4 g
      _ = supp.card * 4 := by simp
      _ ≤ 13 := by omega
  have hsupp4 : supp.card = 4 := by omega
  have hx₀H : x₀ ∈ H := AddSubgroup.subset_closure (by simp)
  have hYH_eq : YH = {⟨x₀, hx₀H⟩} := by
    ext ⟨h, hh⟩; simp [YH, Subtype.ext_iff]
  have hper1 : ∀ g ∈ supp, 1 ≤ (((x₀ +ᵥ B) \ B).filter fun a => π a = g).card := by
    intro g hg
    have h := hper_g g hg
    rw [hYH_eq, Finset.card_singleton, Finset.sum_singleton] at h
    exact h
  have hB_bd : ((x₀ +ᵥ B) \ B).card ≤ 4 := by
    rw [card_vadd_sdiff_compl]; exact hbd x₀ hx₀X
  have hsum_eq4 : ∑ g ∈ supp, (((x₀ +ᵥ B) \ B).filter fun a => π a = g).card = 4 := by
    have hlo : 4 ≤ ∑ g ∈ supp, (((x₀ +ᵥ B) \ B).filter fun a => π a = g).card := by
      calc 4 = ∑ _g ∈ supp, 1 := by simp [hsupp4]
        _ ≤ _ := Finset.sum_le_sum hper1
    have hhi : ∑ g ∈ supp, (((x₀ +ᵥ B) \ B).filter fun a => π a = g).card ≤ 4 := by
      calc ∑ g ∈ supp, (((x₀ +ᵥ B) \ B).filter fun a => π a = g).card
          ≤ ∑ g : G ⧸ H, (((x₀ +ᵥ B) \ B).filter fun a => π a = g).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ supp)
        _ = ((x₀ +ᵥ B) \ B).card :=
            (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
        _ ≤ 4 := hB_bd
    omega
  have hper_eq1 : ∀ g ∈ supp, (((x₀ +ᵥ B) \ B).filter fun a => π a = g).card = 1 := by
    intro g hg
    have h1 := hper1 g hg
    have hrest : ∑ g' ∈ supp.erase g, 1 ≤ ∑ g' ∈ supp.erase g, (((x₀ +ᵥ B) \ B).filter fun a => π a = g').card :=
      Finset.sum_le_sum fun g' hg' => hper1 g' (Finset.mem_of_mem_erase hg')
    have hsplit := Finset.add_sum_erase supp (fun g' => (((x₀ +ᵥ B) \ B).filter fun a => π a = g').card) hg
    have hcard_er : (supp.erase g).card = 3 := by rw [Finset.card_erase_of_mem hg, hsupp4]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_er] at hrest
    omega
  have hπx0 : π x₀ = 0 := (QuotientAddGroup.eq_zero_iff x₀).mpr hx₀H
  have h0B : (0 : G) ∈ B := mem_sdiff.mpr ⟨mem_univ _, h0nA⟩
  have h0_supp : (0 : G ⧸ H) ∈ supp := by
    refine mem_filter.mpr ⟨mem_univ _, Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨h0B, map_zero π⟩⟩⟩
  change B.card ≤ 13
  by_cases hf0 : f 0 ≤ 1
  · have hsplit := Finset.add_sum_erase supp f h0_supp
    have hcard_er : (supp.erase 0).card = 3 := by rw [Finset.card_erase_of_mem h0_supp, hsupp4]
    have hrest : ∑ g ∈ supp.erase 0, f g ≤ 12 := by
      calc ∑ g ∈ supp.erase 0, f g ≤ ∑ _g ∈ supp.erase 0, 4 := Finset.sum_le_sum fun g _ => hf_le4 g
        _ = 12 := by simp [hcard_er]
    omega
  · -- 2 <= f 0: show -x₀ ∈ B.erase 0, then every g ∈ supp.erase 0 has f g <= 1!
    have hf0_ge2 : 2 ≤ f 0 := by omega
    have hx₀_diff0 : x₀ ∈ ((x₀ +ᵥ B) \ B).filter fun a => π a = 0 := by
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨0, h0B, by simp [vadd_eq_add]⟩,
        fun h => (mem_sdiff.mp h).2 hx₀A⟩, hπx0⟩
    have hdiff0_eq : (((x₀ +ᵥ B) \ B).filter fun a => π a = 0) = {x₀} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx₀_diff0, fun y hy => ?_⟩
      by_contra hne
      have hsub : ({x₀, y} : Finset G) ⊆ ((x₀ +ᵥ B) \ B).filter fun a => π a = 0 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne), hper_eq1 0 h0_supp] at this
      omega
    -- Every b ∈ (B ∩ H) \ {0} has x₀ + b ∈ B ∩ H
    let B0 : Finset G := B.filter fun a => π a = 0
    have hstep0 : ∀ b ∈ B0.erase 0, x₀ + b ∈ B0 := by
      intro b hb
      have hb_nz : b ≠ 0 := Finset.ne_of_mem_erase hb
      have hb0 : b ∈ B0 := Finset.mem_of_mem_erase hb
      have hbB : b ∈ B := (mem_filter.mp hb0).1
      have hbπ : π b = 0 := (mem_filter.mp hb0).2
      have hπxb : π (x₀ + b) = 0 := by rw [map_add, hπx0, hbπ, add_zero]
      refine mem_filter.mpr ⟨?_, hπxb⟩
      by_contra hnB
      have hmem : x₀ + b ∈ ((x₀ +ᵥ B) \ B).filter fun a => π a = 0 :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨b, hbB, rfl⟩, hnB⟩, hπxb⟩
      rw [hdiff0_eq, Finset.mem_singleton] at hmem
      have : b = 0 := add_left_cancel (hmem.trans (add_zero x₀).symm)
      exact hb_nz this
    -- Prove -x₀ ∈ B.erase 0
    have hnegx₀ : -x₀ ∈ B.erase 0 := by
      by_contra hnot
      have hstep_er : ∀ b ∈ B0.erase 0, x₀ + b ∈ B0.erase 0 := by
        intro b hb
        refine mem_erase.mpr ⟨?_, hstep0 b hb⟩
        intro hz
        have hbeq : b = -x₀ := by
          calc b = (-x₀) + (x₀ + b) := by abel
            _ = (-x₀) + 0 := by rw [hz]
            _ = -x₀ := add_zero _
        exact hnot (mem_erase.mpr ⟨hbeq ▸ Finset.ne_of_mem_erase hb, hbeq ▸ (mem_filter.mp (Finset.mem_of_mem_erase hb)).1⟩)
      have hB0er_ne : (B0.erase 0).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨h0B, map_zero π⟩)]
        change f 0 - 1 > 0; omega
      rcases hB0er_ne with ⟨b₀, hb₀⟩
      have hiter : ∀ k : ℕ, k • x₀ + b₀ ∈ B0.erase 0 := by
        intro k
        induction k with
        | zero => simpa using hb₀
        | succ k ih =>
          rw [succ_nsmul, add_comm (k • x₀) x₀, add_assoc]
          exact hstep_er _ ih
      have hb₀H : b₀ ∈ H := (QuotientAddGroup.eq_zero_iff b₀).mp (mem_filter.mp (Finset.mem_of_mem_erase hb₀)).2
      have hH_eq : H = AddSubgroup.zmultiples x₀ := by simp [H, AddSubgroup.zmultiples_eq_closure]
      have hb₀_neg : -b₀ ∈ AddSubgroup.zmultiples x₀ := by rw [← hH_eq]; exact H.neg_mem hb₀H
      rcases hb₀_neg with ⟨z, hz⟩
      dsimp only at hz
      have hord : 0 < addOrderOf x₀ := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x₀)
      let r : ℕ := (z % (addOrderOf x₀ : ℤ)).toNat
      have hr : r • x₀ = -b₀ := by
        have hmod : (r : ℤ) • x₀ = z • x₀ := by
          have hnn : 0 ≤ z % (addOrderOf x₀ : ℤ) := Int.emod_nonneg z (by omega)
          rw [Int.toNat_of_nonneg hnn]
          have hdiv : z % (addOrderOf x₀ : ℤ) = z - (addOrderOf x₀ : ℤ) * (z / (addOrderOf x₀ : ℤ)) := by
            have h := Int.mul_ediv_add_emod z (addOrderOf x₀ : ℤ); omega
          calc (z % (addOrderOf x₀ : ℤ)) • x₀
              = (z - (addOrderOf x₀ : ℤ) * (z / (addOrderOf x₀ : ℤ))) • x₀ := by rw [hdiv]
            _ = z • x₀ - ((addOrderOf x₀ : ℤ) * (z / (addOrderOf x₀ : ℤ))) • x₀ := by rw [sub_zsmul, ← sub_eq_add_neg]
            _ = z • x₀ - (z / (addOrderOf x₀ : ℤ)) • ((addOrderOf x₀ : ℤ) • x₀) := by rw [mul_comm, mul_zsmul]
            _ = z • x₀ := by rw [natCast_zsmul, addOrderOf_nsmul_eq_zero, smul_zero, sub_zero]
        rw [← natCast_zsmul, hmod, hz]
      have h0mem := hiter r
      rw [hr, neg_add_cancel] at h0mem
      exact (Finset.notMem_erase 0 B0) h0mem
    -- Now every g ∈ supp.erase 0 has f g ≤ 1
    have hfg_le1 : ∀ g ∈ supp.erase 0, f g ≤ 1 := by
      intro g hg
      have hg_nz : g ≠ 0 := Finset.ne_of_mem_erase hg
      have hg_supp : g ∈ supp := Finset.mem_of_mem_erase hg
      by_contra hge2
      push Not at hge2
      let Bg : Finset G := B.filter fun a => π a = g
      let Dg : Finset G := ((x₀ +ᵥ B) \ B).filter fun a => π a = g
      have hDg_card : Dg.card = 1 := hper_eq1 g hg_supp
      -- Map Bg → x₀ +ᵥ Bg; since |Dg| = 1 < |Bg|, some b ∈ Bg has x₀ + b ∈ B!
      have hex_in : ∃ b ∈ Bg, x₀ + b ∈ B := by
        by_contra hall; push Not at hall
        have hsub : Bg.image (fun b => x₀ + b) ⊆ Dg := by
          intro y hy; rcases mem_image.mp hy with ⟨b, hb, rfl⟩
          have hbB : b ∈ B := (mem_filter.mp hb).1
          have hbπ : π b = g := (mem_filter.mp hb).2
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨b, hbB, rfl⟩, hall b hb⟩, ?_⟩
          rw [map_add, hπx0, zero_add, hbπ]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (add_right_injective x₀), hDg_card] at hc
        change f g ≤ 1 at hc; omega
      rcases hex_in with ⟨b, hb, hxbB⟩
      have hbB : b ∈ B := (mem_filter.mp hb).1
      have hbπ : π b = g := (mem_filter.mp hb).2
      have hb_nz : b ≠ 0 := fun h0 => hg_nz (by rw [← hbπ, h0, map_zero])
      have hxb_nz : x₀ + b ≠ 0 := fun h0 => hg_nz (by
        have : π (x₀ + b) = 0 := by rw [h0, map_zero]
        rw [map_add, hπx0, zero_add, hbπ] at this; exact this)
      have hbad := hsf (-x₀) (x₀ + b) hnegx₀ (mem_erase.mpr ⟨hxb_nz, hxbB⟩)
      rw [neg_add_cancel_left] at hbad
      exact hbad (mem_erase.mpr ⟨hb_nz, hbB⟩)
    have hsplit := Finset.add_sum_erase supp f h0_supp
    have hcard_er : (supp.erase 0).card = 3 := by rw [Finset.card_erase_of_mem h0_supp, hsupp4]
    have hrest : ∑ g ∈ supp.erase 0, f g ≤ 3 := by
      calc ∑ g ∈ supp.erase 0, f g ≤ ∑ _g ∈ supp.erase 0, 1 := Finset.sum_le_sum hfg_le1
        _ = 3 := by simp [hcard_er]
    have hf0_le4 : f 0 ≤ 4 := hf_le4 0
    omega

/-- In ZMod 3 x ZMod 4, no subset of size 3 or 4 has combined (1,0)- and (0,1)-boundary <= 2. -/
lemma zmod3x4_boundary_le_two (S : Finset (ZMod 3 × ZMod 4)) (hSle4 : S.card ≤ 4)
    (hbd : ((((1 : ZMod 3), (0 : ZMod 4)) +ᵥ S) \ S).card +
      ((((0 : ZMod 3), (1 : ZMod 4)) +ᵥ S) \ S).card ≤ 2) :
    S.card ≤ 2 := by
  let e1 : ZMod 3 × ZMod 4 := (1, 0)
  let e2 : ZMod 3 × ZMod 4 := (0, 1)
  let b3 := ((e1 +ᵥ S) \ S).card
  let b4 := ((e2 +ᵥ S) \ S).card
  have hbd' : b3 + b4 ≤ 2 := hbd
  let row : ZMod 4 → Finset (ZMod 3) := fun v => Finset.univ.filter fun u : ZMod 3 => (u, v) ∈ S
  let col : ZMod 3 → Finset (ZMod 4) := fun u => Finset.univ.filter fun v : ZMod 4 => (u, v) ∈ S
  have hS_row : S.card = ∑ v : ZMod 4, (row v).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (fun _ _ => mem_univ _)]
    apply Finset.sum_congr rfl; intro v _
    refine Finset.card_bij (fun p _ => p.1) (fun p hp => mem_filter.mpr ⟨mem_univ _, by
      rcases p with ⟨a, b⟩; rcases mem_filter.mp hp with ⟨h1, h2⟩; dsimp only at h2 ⊢; rwa [← h2]⟩)
      (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm))
      (fun u hu => ⟨(u, v), mem_filter.mpr ⟨(mem_filter.mp hu).2, rfl⟩, rfl⟩)
  have hS_col : S.card = ∑ u : ZMod 3, (col u).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => mem_univ _)]
    apply Finset.sum_congr rfl; intro u _
    refine Finset.card_bij (fun p _ => p.2) (fun p hp => mem_filter.mpr ⟨mem_univ _, by
      rcases p with ⟨a, b⟩; rcases mem_filter.mp hp with ⟨h1, h2⟩; dsimp only at h2 ⊢; rwa [← h2]⟩)
      (fun p₁ hp₁ p₂ hp₂ h => Prod.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) h)
      (fun v hv => ⟨(u, v), mem_filter.mpr ⟨(mem_filter.mp hv).2, rfl⟩, rfl⟩)
  have hrow_bd : (Finset.univ.filter fun v : ZMod 4 => 0 < (row v).card ∧ (row v).card < 3).card ≤ b3 := by
    have hper : ∀ v : ZMod 4, 0 < (row v).card → (row v).card < 3 →
        1 ≤ (((e1 +ᵥ S) \ S).filter fun p => p.2 = v).card := by
      intro v hpos hlt
      by_contra h0; push Not at h0
      have hstep : ∀ u : ZMod 3, u ∈ row v → u + 1 ∈ row v := by
        intro u hu
        by_contra hnot
        have hmem : (u + 1, v) ∈ ((e1 +ᵥ S) \ S).filter fun p => p.2 = v := by
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨(u, v), (mem_filter.mp hu).2, ?_⟩,
            fun hm => hnot (mem_filter.mpr ⟨mem_univ _, hm⟩)⟩, rfl⟩
          ext <;> simp [e1, vadd_eq_add, add_comm]
        have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
      rcases Finset.card_pos.mp hpos with ⟨u₀, hu₀⟩
      have h3all : ∀ x : ZMod 3, (Finset.univ : Finset (ZMod 3)) = {x, x + 1, x + 1 + 1} := by decide
      have hall : ∀ u : ZMod 3, u ∈ row v := by
        intro u
        have h1 := hstep u₀ hu₀; have h2 := hstep (u₀ + 1) h1
        have : u ∈ ({u₀, u₀ + 1, u₀ + 1 + 1} : Finset (ZMod 3)) := h3all u₀ ▸ mem_univ u
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have : (row v).card = 3 := by
        rw [Finset.eq_univ_iff_forall.mpr hall]; decide
      omega
    calc (Finset.univ.filter fun v : ZMod 4 => 0 < (row v).card ∧ (row v).card < 3).card
        = ∑ _v ∈ Finset.univ.filter fun v : ZMod 4 => 0 < (row v).card ∧ (row v).card < 3, 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ.filter fun v : ZMod 4 => 0 < (row v).card ∧ (row v).card < 3,
            (((e1 +ᵥ S) \ S).filter fun p => p.2 = v).card :=
          Finset.sum_le_sum fun v hv => hper v (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
      _ ≤ ∑ v : ZMod 4, (((e1 +ᵥ S) \ S).filter fun p => p.2 = v).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = b3 := (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
  have hcol_bd : (Finset.univ.filter fun u : ZMod 3 => 0 < (col u).card ∧ (col u).card < 4).card ≤ b4 := by
    have hper : ∀ u : ZMod 3, 0 < (col u).card → (col u).card < 4 →
        1 ≤ (((e2 +ᵥ S) \ S).filter fun p => p.1 = u).card := by
      intro u hpos hlt
      by_contra h0; push Not at h0
      have hstep : ∀ v : ZMod 4, v ∈ col u → v + 1 ∈ col u := by
        intro v hv
        by_contra hnot
        have hmem : (u, v + 1) ∈ ((e2 +ᵥ S) \ S).filter fun p => p.1 = u := by
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨(u, v), (mem_filter.mp hv).2, ?_⟩,
            fun hm => hnot (mem_filter.mpr ⟨mem_univ _, hm⟩)⟩, rfl⟩
          ext <;> simp [e2, vadd_eq_add, add_comm]
        have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
      rcases Finset.card_pos.mp hpos with ⟨v₀, hv₀⟩
      have h4all : ∀ x : ZMod 4, (Finset.univ : Finset (ZMod 4)) = {x, x + 1, x + 1 + 1, x + 1 + 1 + 1} := by decide
      have hall : ∀ v : ZMod 4, v ∈ col u := by
        intro v
        have h1 := hstep v₀ hv₀; have h2 := hstep (v₀ + 1) h1; have h3 := hstep (v₀ + 1 + 1) h2
        have : v ∈ ({v₀, v₀ + 1, v₀ + 1 + 1, v₀ + 1 + 1 + 1} : Finset (ZMod 4)) := h4all v₀ ▸ mem_univ v
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> assumption
      have : (col u).card = 4 := by
        rw [Finset.eq_univ_iff_forall.mpr hall]; decide
      omega
    calc (Finset.univ.filter fun u : ZMod 3 => 0 < (col u).card ∧ (col u).card < 4).card
        = ∑ _u ∈ Finset.univ.filter fun u : ZMod 3 => 0 < (col u).card ∧ (col u).card < 4, 1 := by simp
      _ ≤ ∑ u ∈ Finset.univ.filter fun u : ZMod 3 => 0 < (col u).card ∧ (col u).card < 4,
            (((e2 +ᵥ S) \ S).filter fun p => p.1 = u).card :=
          Finset.sum_le_sum fun u hu => hper u (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2
      _ ≤ ∑ u : ZMod 3, (((e2 +ᵥ S) \ S).filter fun p => p.1 = u).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = b4 := (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
  -- Direct case check on the 3 column sizes and 4 row sizes!
  have hu3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hu4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hcol_sum : (col 0).card + (col 1).card + (col 2).card = S.card := by
    rw [hS_col, hu3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  have hrow_sum : (row 0).card + (row 1).card + (row 2).card + (row 3).card = S.card := by
    rw [hS_row, hu4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  have hrow_le3 : ∀ v : ZMod 4, (row v).card ≤ 3 := fun v => (Finset.card_le_univ _).trans (by decide)
  have hcol_le4 : ∀ u : ZMod 3, (col u).card ≤ 4 := fun u => (Finset.card_le_univ _).trans (by decide)
  -- Express partial row and col counts as explicit sums
  have hpr : (if 0 < (row 0).card ∧ (row 0).card < 3 then 1 else 0) +
      (if 0 < (row 1).card ∧ (row 1).card < 3 then 1 else 0) +
      (if 0 < (row 2).card ∧ (row 2).card < 3 then 1 else 0) +
      (if 0 < (row 3).card ∧ (row 3).card < 3 then 1 else 0) ≤ b3 := by
    have h := hrow_bd
    rw [Finset.card_filter, hu4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h
    omega
  have hpc : (if 0 < (col 0).card ∧ (col 0).card < 4 then 1 else 0) +
      (if 0 < (col 1).card ∧ (col 1).card < 4 then 1 else 0) +
      (if 0 < (col 2).card ∧ (col 2).card < 4 then 1 else 0) ≤ b4 := by
    have h := hcol_bd
    rw [Finset.card_filter, hu3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h
    omega
  -- Also if some row has size 3, then every col has size >= 1; if some col has size 4, every row has size >= 1!
  have hfull_row : ∀ v : ZMod 4, (row v).card = 3 → ∀ u : ZMod 3, 1 ≤ (col u).card := by
    intro v hv u
    have hmem : u ∈ row v := by
      have : row v = Finset.univ := Finset.eq_univ_of_card (row v) (by rw [hv]; decide)
      rw [this]; exact mem_univ u
    exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmem).2⟩⟩
  have hfull_col : ∀ u : ZMod 3, (col u).card = 4 → ∀ v : ZMod 4, 1 ≤ (row v).card := by
    intro u hu v
    have hmem : v ∈ col u := by
      have : col u = Finset.univ := Finset.eq_univ_of_card (col u) (by rw [hu]; decide)
      rw [this]; exact mem_univ v
    exact Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmem).2⟩⟩
  have hsingle_col : ∀ u : ZMod 3, (col u).card = S.card → ∀ v : ZMod 4, (row v).card ≤ 1 := by
    intro u hu v
    have hsub : row v ⊆ {u} := by
      intro u' hu'
      have hpos : 0 < (col u').card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu').2⟩⟩
      by_contra hne
      have hne' : u' ≠ u := by simpa using hne
      have h2 : (col u).card + (col u').card ≤ S.card := by
        have := Finset.sum_le_sum_of_subset (f := fun w : ZMod 3 => (col w).card)
          (Finset.subset_univ ({u, u'} : Finset (ZMod 3)))
        rw [Finset.sum_pair hne'.symm, ← hS_col] at this
        exact this
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcnt4 : ∀ n0 n1 n2 n3 : ℕ, n0 ≤ 2 → n1 ≤ 2 → n2 ≤ 2 → n3 ≤ 2 → 3 ≤ n0 + n1 + n2 + n3 →
      2 ≤ (if 0 < n0 ∧ n0 < 3 then 1 else 0) + (if 0 < n1 ∧ n1 < 3 then 1 else 0) +
          (if 0 < n2 ∧ n2 < 3 then 1 else 0) + (if 0 < n3 ∧ n3 < 3 then 1 else 0) := by
    intro n0 n1 n2 n3 h0 h1 h2 h3 hs; split_ifs <;> omega
  have hcnt3 : ∀ c0 c1 c2 : ℕ, c0 ≤ 2 → c1 ≤ 2 → c2 ≤ 2 → 3 ≤ c0 + c1 + c2 →
      2 ≤ (if 0 < c0 ∧ c0 < 4 then 1 else 0) + (if 0 < c1 ∧ c1 < 4 then 1 else 0) +
          (if 0 < c2 ∧ c2 < 4 then 1 else 0) := by
    intro c0 c1 c2 h0 h1 h2 hs; split_ifs <;> omega
  have hcnt3_4 : ∀ c0 c1 c2 : ℕ, c0 ≤ 3 → c1 ≤ 3 → c2 ≤ 3 → c0 + c1 + c2 = 4 →
      2 ≤ (if 0 < c0 ∧ c0 < 4 then 1 else 0) + (if 0 < c1 ∧ c1 < 4 then 1 else 0) +
          (if 0 < c2 ∧ c2 < 4 then 1 else 0) := by
    intro c0 c1 c2 h0 h1 h2 hs; split_ifs <;> omega
  by_contra hge3
  have h34 : S.card = 3 ∨ S.card = 4 := by omega
  rcases h34 with hS3 | hS4
  · by_cases hr0 : (row 0).card = 3 ∨ (row 1).card = 3 ∨ (row 2).card = 3 ∨ (row 3).card = 3
    · have hc1 : ∀ u : ZMod 3, 1 ≤ (col u).card := fun u => by
        rcases hr0 with h | h | h | h <;> exact hfull_row _ h u
      have h0 := hc1 0; have h1 := hc1 1; have h2 := hc1 2
      have : 3 ≤ b4 := by split_ifs at hpc <;> omega
      omega
    · push Not at hr0
      have hb3_ge2 : 2 ≤ b3 := (hcnt4 _ _ _ _ (by have := hrow_le3 0; omega) (by have := hrow_le3 1; omega)
        (by have := hrow_le3 2; omega) (by have := hrow_le3 3; omega) (by omega)).trans hpr
      by_cases h1c : (col 0).card = 3 ∨ (col 1).card = 3 ∨ (col 2).card = 3
      · have hr1 : ∀ v : ZMod 4, (row v).card ≤ 1 := fun v => by
          rcases h1c with h | h | h <;> exact hsingle_col _ (h.trans hS3.symm) v
        have a0 := hr1 0; have a1 := hr1 1; have a2 := hr1 2; have a3 := hr1 3
        have : 3 ≤ b3 := by split_ifs at hpr <;> omega
        omega
      · push Not at h1c
        have hb4_ge2 : 2 ≤ b4 := (hcnt3 _ _ _ (by omega) (by omega) (by omega) (by omega)).trans hpc
        omega
  · by_cases hc4 : (col 0).card = 4 ∨ (col 1).card = 4 ∨ (col 2).card = 4
    · have hr1 : ∀ v : ZMod 4, 1 ≤ (row v).card := fun v => by
        rcases hc4 with h | h | h <;> exact hfull_col _ h v
      have a0 := hr1 0; have a1 := hr1 1; have a2 := hr1 2; have a3 := hr1 3
      have : 4 ≤ b3 := by split_ifs at hpr <;> omega
      omega
    · push Not at hc4
      by_cases hr3 : (row 0).card = 3 ∨ (row 1).card = 3 ∨ (row 2).card = 3 ∨ (row 3).card = 3
      · have hc1 : ∀ u : ZMod 3, 1 ≤ (col u).card := fun u => by
          rcases hr3 with h | h | h | h <;> exact hfull_row _ h u
        have h0 := hc1 0; have h1 := hc1 1; have h2 := hc1 2
        have : 3 ≤ b4 := by split_ifs at hpc <;> omega
        omega
      · push Not at hr3
        have hb3_ge2 : 2 ≤ b3 := (hcnt4 _ _ _ _ (by have := hrow_le3 0; omega) (by have := hrow_le3 1; omega)
          (by have := hrow_le3 2; omega) (by have := hrow_le3 3; omega) (by omega)).trans hpr
        have hb4_ge2 : 2 ≤ b4 := (hcnt3_4 _ _ _ (by have := hcol_le4 0; omega) (by have := hcol_le4 1; omega)
          (by have := hcol_le4 2; omega) (by omega)).trans hpc
        omega

/-- ZMod 12 complement bound: with Y = {x₃, x₄} of orders 3 and 4, |G / H| >= 5, |B| <= 12. -/
lemma zmod12_complement_le_12 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X A : Finset G) (x₃ x₄ : G) (hx3X : x₃ ∈ X) (hx4X : x₄ ∈ X)
    (hord3 : addOrderOf x₃ = 3) (hord4 : addOrderOf x₄ = 4)
    (h0X : 0 ∉ X) (hgen : AddSubgroup.closure (X : Set G) = ⊤)
    (hbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 4)
    (hA_big : 16 < A.card)
    [Fintype (G ⧸ AddSubgroup.closure ({x₃, x₄} : Set G))]
    (hQ_card : 5 ≤ Fintype.card (G ⧸ AddSubgroup.closure ({x₃, x₄} : Set G))) :
    (Finset.univ \ A).card ≤ 12 := by
  classical
  let Y : Finset G := {x₃, x₄}
  let H := AddSubgroup.closure (Y : Set G)
  have hx3H : x₃ ∈ H := AddSubgroup.subset_closure (by simp [Y])
  have hx4H : x₄ ∈ H := AddSubgroup.subset_closure (by simp [Y])
  have h3x3 : 3 • x₃ = 0 := hord3 ▸ addOrderOf_nsmul_eq_zero x₃
  have h4x4 : 4 • x₄ = 0 := hord4 ▸ addOrderOf_nsmul_eq_zero x₄
  -- Construct explicit isomorphism φ : ZMod 3 × ZMod 4 ≃+ H
  let φ_hom : ZMod 3 × ZMod 4 →+ H :=
    { toFun := fun p => ⟨p.1.val • x₃ + p.2.val • x₄, H.add_mem (H.nsmul_mem hx3H _) (H.nsmul_mem hx4H _)⟩
      map_zero' := by ext; simp
      map_add' := fun p q => by
        ext
        change (p.1 + q.1).val • x₃ + (p.2 + q.2).val • x₄ = (p.1.val • x₃ + p.2.val • x₄) + (q.1.val • x₃ + q.2.val • x₄)
        have h1 : (p.1 + q.1).val • x₃ = p.1.val • x₃ + q.1.val • x₃ := by
          rw [← add_nsmul, ZMod.val_add]
          set m := p.1.val + q.1.val
          have hdiv := Nat.div_add_mod m 3
          conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, h3x3, smul_zero, zero_add]
        have h2 : (p.2 + q.2).val • x₄ = p.2.val • x₄ + q.2.val • x₄ := by
          rw [← add_nsmul, ZMod.val_add]
          set m := p.2.val + q.2.val
          have hdiv := Nat.div_add_mod m 4
          conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, h4x4, smul_zero, zero_add]
        rw [h1, h2]; abel }
  have hφ_inj : Function.Injective φ_hom := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ h0
    have hsum : u.val • x₃ + v.val • x₄ = 0 := congrArg Subtype.val h0
    have h4 : 4 • (u.val • x₃ + v.val • x₄) = 0 := by rw [hsum, smul_zero]
    have h4v : 4 • (v.val • x₄) = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, h4x4, smul_zero]
    rw [smul_add, h4v, add_zero, ← mul_nsmul] at h4
    have hdvd3 : 3 ∣ u.val * 4 := by
      have h := addOrderOf_dvd_of_nsmul_eq_zero h4; rwa [hord3] at h
    have hu0 : u = 0 := by
      have : u.val < 3 := u.val_lt
      exact ZMod.val_injective 3 (by change u.val = 0; omega)
    rw [hu0, ZMod.val_zero, zero_smul, zero_add] at hsum
    have hdvd4 : 4 ∣ v.val := by
      have h := addOrderOf_dvd_of_nsmul_eq_zero hsum; rwa [hord4] at h
    have hv0 : v = 0 := by
      have : v.val < 4 := v.val_lt
      exact ZMod.val_injective 4 (by change v.val = 0; omega)
    exact Prod.ext hu0 hv0
  have hφ_surj : Function.Surjective φ_hom := by
    rintro ⟨x, hx⟩
    have hle : H ≤ (φ_hom.range).map H.subtype := by
      rw [AddSubgroup.closure_le]
      intro w hw
      simp only [Y, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw | hw
      · rw [hw]; refine ⟨⟨x₃, hx3H⟩, ⟨((1 : ZMod 3), (0 : ZMod 4)), Subtype.ext ?_⟩, rfl⟩
        change (1 : ZMod 3).val • x₃ + (0 : ZMod 4).val • x₄ = x₃
        rw [show (1 : ZMod 3).val = 1 from rfl, show (0 : ZMod 4).val = 0 from rfl]; simp
      · rw [hw]; refine ⟨⟨x₄, hx4H⟩, ⟨((0 : ZMod 3), (1 : ZMod 4)), Subtype.ext ?_⟩, rfl⟩
        change (0 : ZMod 3).val • x₃ + (1 : ZMod 4).val • x₄ = x₄
        rw [show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl]; simp
    rcases hle hx with ⟨⟨y, hy⟩, ⟨p, hp⟩, hxy⟩
    exact ⟨p, hp.trans (Subtype.ext hxy)⟩
  let φ : ZMod 3 × ZMod 4 ≃+ H := AddEquiv.ofBijective φ_hom ⟨hφ_inj, hφ_surj⟩
  have hH_card : Fintype.card H = 12 := by
    rw [← Fintype.card_congr φ.toEquiv]; decide
  have hQ_card' : 5 ≤ Fintype.card (G ⧸ H) := by
    have hHeq : H = AddSubgroup.closure ({x₃, x₄} : Set G) := by simp [H, Y]
    rw [← Nat.card_eq_fintype_card]; rw [← Nat.card_eq_fintype_card] at hQ_card
    rwa [hHeq]
  let B := Finset.univ \ A
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let f : G ⧸ H → ℕ := fun g => (B.filter fun a => π a = g).card
  let supp := Finset.univ.filter fun g : G ⧸ H => 0 < f g
  let YH : Finset H := Finset.univ.filter fun h : H => h.1 ∈ Y
  have hYX : Y ⊆ X := by
    intro w hw; simp only [Y, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  obtain ⟨_, hsupp_le4, hf_le4, hper_g⟩ :=
    boundary_compl_decomp 4 (by omega) X Y A h0X hgen hYX hbd H rfl (by omega) hQ_card' hA_big
  dsimp only at hsupp_le4 hf_le4 hper_g
  change supp.card ≤ 4 at hsupp_le4
  change ∀ g : G ⧸ H, f g ≤ 4 at hf_le4
  change ∀ g ∈ supp, YH.card ≤ ∑ y ∈ YH, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card at hper_g
  have hB_sum : B.card = ∑ g ∈ supp, f g := by
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => mem_univ _)]
    symm; apply Finset.sum_subset (Finset.subset_univ supp)
    intro g _ hgn
    simp only [supp, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hgn; exact hgn
  by_cases hsupp3 : supp.card ≤ 3
  · calc B.card = ∑ g ∈ supp, f g := hB_sum
      _ ≤ ∑ _g ∈ supp, 4 := Finset.sum_le_sum fun g _ => hf_le4 g
      _ = supp.card * 4 := by simp
      _ ≤ 12 := by omega
  have hsupp4 : supp.card = 4 := by omega
  have hx3_ne_x4 : x₃ ≠ x₄ := fun h => by rw [h] at hord3; omega
  have hYH_eq : YH = {⟨x₃, hx3H⟩, ⟨x₄, hx4H⟩} := by
    ext ⟨h, hh⟩; simp [YH, Y, Subtype.ext_iff]
  have hYH_card : YH.card = 2 := by
    rw [hYH_eq, Finset.card_pair (fun h => hx3_ne_x4 (congrArg Subtype.val h))]
  have hper2 : ∀ g ∈ supp,
      2 ≤ (((x₃ +ᵥ B) \ B).filter fun a => π a = g).card +
          (((x₄ +ᵥ B) \ B).filter fun a => π a = g).card := by
    intro g hg
    have h := hper_g g hg
    rw [hYH_card, hYH_eq, Finset.sum_pair (fun h => hx3_ne_x4 (congrArg Subtype.val h))] at h
    exact h
  have hB_bd3 : ((x₃ +ᵥ B) \ B).card ≤ 4 := by rw [card_vadd_sdiff_compl]; exact hbd x₃ hx3X
  have hB_bd4 : ((x₄ +ᵥ B) \ B).card ≤ 4 := by rw [card_vadd_sdiff_compl]; exact hbd x₄ hx4X
  have hper_eq2 : ∀ g ∈ supp,
      (((x₃ +ᵥ B) \ B).filter fun a => π a = g).card +
      (((x₄ +ᵥ B) \ B).filter fun a => π a = g).card = 2 := by
    have hsum_le8 : ∑ g ∈ supp, ((((x₃ +ᵥ B) \ B).filter fun a => π a = g).card +
        (((x₄ +ᵥ B) \ B).filter fun a => π a = g).card) ≤ 8 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ g ∈ supp, (((x₃ +ᵥ B) \ B).filter fun a => π a = g).card ≤ 4 := by
        calc _ ≤ ∑ g : G ⧸ H, (((x₃ +ᵥ B) \ B).filter fun a => π a = g).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ supp)
          _ = ((x₃ +ᵥ B) \ B).card := (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
          _ ≤ 4 := hB_bd3
      have h2 : ∑ g ∈ supp, (((x₄ +ᵥ B) \ B).filter fun a => π a = g).card ≤ 4 := by
        calc _ ≤ ∑ g : G ⧸ H, (((x₄ +ᵥ B) \ B).filter fun a => π a = g).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ supp)
          _ = ((x₄ +ᵥ B) \ B).card := (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
          _ ≤ 4 := hB_bd4
      omega
    intro g hg
    have hge := hper2 g hg
    have hrest : ∑ g' ∈ supp.erase g, 2 ≤
        ∑ g' ∈ supp.erase g, ((((x₃ +ᵥ B) \ B).filter fun a => π a = g').card +
          (((x₄ +ᵥ B) \ B).filter fun a => π a = g').card) :=
      Finset.sum_le_sum fun g' hg' => hper2 g' (Finset.mem_of_mem_erase hg')
    have hsplit := Finset.add_sum_erase supp (fun g' => (((x₃ +ᵥ B) \ B).filter fun a => π a = g').card +
      (((x₄ +ᵥ B) \ B).filter fun a => π a = g').card) hg
    have hcard_er : (supp.erase g).card = 3 := by rw [Finset.card_erase_of_mem hg, hsupp4]
    simp only [Finset.sum_const, smul_eq_mul, hcard_er] at hrest
    omega
  have hπH : ∀ y ∈ H, π y = 0 := fun y hy => (QuotientAddGroup.eq_zero_iff y).mpr hy
  have hf_le2 : ∀ g ∈ supp, f g ≤ 2 := by
    intro g hg
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective H g
    change f (π r) ≤ 2
    let S : Finset (ZMod 3 × ZMod 4) := Finset.univ.filter fun p => r + (φ p).1 ∈ B
    have hS_card : S.card = f (π r) := by
      refine Finset.card_bij (fun p _ => r + (φ p).1) ?_ ?_ ?_
      · intro p hp
        refine mem_filter.mpr ⟨(mem_filter.mp hp).2, ?_⟩
        rw [map_add, hπH _ (φ p).2, add_zero]
      · intro p₁ _ p₂ _ heq; exact φ.injective (Subtype.ext (add_left_cancel heq))
      · intro a ha; rcases mem_filter.mp ha with ⟨haB, haπ⟩
        have hsub : a - r ∈ H := by
          rw [← QuotientAddGroup.eq_zero_iff]; change π (a - r) = 0; rw [map_sub, haπ, sub_self]
        refine ⟨φ.symm ⟨a - r, hsub⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa [φ.apply_symm_apply, add_sub_cancel] using haB
        · simp [φ.apply_symm_apply, add_sub_cancel]
    have hφ10 : (φ ((1 : ZMod 3), (0 : ZMod 4))).1 = x₃ := by
      change (1 : ZMod 3).val • x₃ + (0 : ZMod 4).val • x₄ = x₃
      rw [show (1 : ZMod 3).val = 1 from rfl, show (0 : ZMod 4).val = 0 from rfl]; simp
    have hφ01 : (φ ((0 : ZMod 3), (1 : ZMod 4))).1 = x₄ := by
      change (0 : ZMod 3).val • x₃ + (1 : ZMod 4).val • x₄ = x₄
      rw [show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl]; simp
    let e1 : ZMod 3 × ZMod 4 := (1, 0)
    let e2 : ZMod 3 × ZMod 4 := (0, 1)
    have hbd3_eq : ((e1 +ᵥ S) \ S).card = (((x₃ +ᵥ B) \ B).filter fun a => π a = π r).card := by
      refine Finset.card_bij (fun p _ => r + (φ p).1) ?_ ?_ ?_
      · intro p hp
        rcases mem_sdiff.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_vadd_finset.mp h1 with ⟨q, hq, rfl⟩
        have hqB : r + (φ q).1 ∈ B := (mem_filter.mp hq).2
        have hshift : r + (φ (e1 +ᵥ q)).1 = x₃ + (r + (φ q).1) := by
          rw [vadd_eq_add, map_add, AddSubgroup.coe_add, hφ10]; abel
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨r + (φ q).1, hqB, hshift.symm⟩,
          fun hm => h2 (mem_filter.mpr ⟨mem_univ _, hm⟩)⟩, ?_⟩
        rw [map_add, hπH _ (φ _).2, add_zero]
      · intro p₁ _ p₂ _ heq; exact φ.injective (Subtype.ext (add_left_cancel heq))
      · intro a ha
        rcases mem_filter.mp ha with ⟨ha_diff, haπ⟩
        rcases mem_sdiff.mp ha_diff with ⟨ha1, ha2⟩
        rcases Finset.mem_vadd_finset.mp ha1 with ⟨b, hbB, rfl⟩
        have hsub : (x₃ +ᵥ b) - r ∈ H := by
          rw [← QuotientAddGroup.eq_zero_iff]; change π ((x₃ +ᵥ b) - r) = 0; rw [map_sub, haπ, sub_self]
        have hbsub : b - r ∈ H := by
          have : b - r = ((x₃ +ᵥ b) - r) - x₃ := by simp [vadd_eq_add]; abel
          rw [this]; exact H.sub_mem hsub hx3H
        refine ⟨φ.symm ⟨(x₃ +ᵥ b) - r, hsub⟩, mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr
          ⟨φ.symm ⟨b - r, hbsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [φ.apply_symm_apply, add_sub_cancel] using hbB⟩, ?_⟩,
          fun hm => ha2 (by simpa [φ.apply_symm_apply, add_sub_cancel] using (mem_filter.mp hm).2)⟩,
          by simp [φ.apply_symm_apply, add_sub_cancel]⟩
        apply φ.injective; ext
        rw [vadd_eq_add, map_add, AddSubgroup.coe_add, hφ10, φ.apply_symm_apply, φ.apply_symm_apply]
        simp [vadd_eq_add]; abel
    have hbd4_eq : ((e2 +ᵥ S) \ S).card = (((x₄ +ᵥ B) \ B).filter fun a => π a = π r).card := by
      refine Finset.card_bij (fun p _ => r + (φ p).1) ?_ ?_ ?_
      · intro p hp
        rcases mem_sdiff.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_vadd_finset.mp h1 with ⟨q, hq, rfl⟩
        have hqB : r + (φ q).1 ∈ B := (mem_filter.mp hq).2
        have hshift : r + (φ (e2 +ᵥ q)).1 = x₄ + (r + (φ q).1) := by
          rw [vadd_eq_add, map_add, AddSubgroup.coe_add, hφ01]; abel
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨r + (φ q).1, hqB, hshift.symm⟩,
          fun hm => h2 (mem_filter.mpr ⟨mem_univ _, hm⟩)⟩, ?_⟩
        rw [map_add, hπH _ (φ _).2, add_zero]
      · intro p₁ _ p₂ _ heq; exact φ.injective (Subtype.ext (add_left_cancel heq))
      · intro a ha
        rcases mem_filter.mp ha with ⟨ha_diff, haπ⟩
        rcases mem_sdiff.mp ha_diff with ⟨ha1, ha2⟩
        rcases Finset.mem_vadd_finset.mp ha1 with ⟨b, hbB, rfl⟩
        have hsub : (x₄ +ᵥ b) - r ∈ H := by
          rw [← QuotientAddGroup.eq_zero_iff]; change π ((x₄ +ᵥ b) - r) = 0; rw [map_sub, haπ, sub_self]
        have hbsub : b - r ∈ H := by
          have : b - r = ((x₄ +ᵥ b) - r) - x₄ := by simp [vadd_eq_add]; abel
          rw [this]; exact H.sub_mem hsub hx4H
        refine ⟨φ.symm ⟨(x₄ +ᵥ b) - r, hsub⟩, mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr
          ⟨φ.symm ⟨b - r, hbsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [φ.apply_symm_apply, add_sub_cancel] using hbB⟩, ?_⟩,
          fun hm => ha2 (by simpa [φ.apply_symm_apply, add_sub_cancel] using (mem_filter.mp hm).2)⟩,
          by simp [φ.apply_symm_apply, add_sub_cancel]⟩
        apply φ.injective; ext
        rw [vadd_eq_add, map_add, AddSubgroup.coe_add, hφ01, φ.apply_symm_apply, φ.apply_symm_apply]
        simp [vadd_eq_add]; abel
    have hle := zmod3x4_boundary_le_two S (hS_card.symm ▸ hf_le4 (π r))
      (by change ((e1 +ᵥ S) \ S).card + ((e2 +ᵥ S) \ S).card ≤ 2; rw [hbd3_eq, hbd4_eq, hper_eq2 (π r) hg])
    omega
  calc B.card = ∑ g ∈ supp, f g := hB_sum
    _ ≤ ∑ _g ∈ supp, 2 := Finset.sum_le_sum hf_le2
    _ = 8 := by simp [hsupp4]
    _ ≤ 12 := by omega

/-! ### Section 9: ZMod 6 x ZMod 6 exceptional cases (len 9 and len 8 boundary) -/

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

private lemma zmod3_sq_add_self (d : ZMod 3 × ZMod 3) : d + d = -d := by
  rcases d with ⟨d1, d2⟩; revert d1 d2; decide

private lemma zmod3_sq_neg_add_neg (d : ZMod 3 × ZMod 3) : -d + -d = d := by
  rcases d with ⟨d1, d2⟩; revert d1 d2; decide

private lemma zmod3_sq_basis_equiv (u v : ZMod 3 × ZMod 3)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (huv0 : u + v ≠ 0) :
    ∃ ψ : ZMod 3 × ZMod 3 ≃+ ZMod 3 × ZMod 3, ψ (1, 0) = u ∧ ψ (0, 1) = v := by
  have h3x : ∀ x : ZMod 3 × ZMod 3, 3 • x = 0 := fun x => by rcases x with ⟨a, b⟩; revert a b; decide
  have h2neg : ∀ x : ZMod 3 × ZMod 3, 2 • x = -x := fun x => by rcases x with ⟨a, b⟩; revert a b; decide
  let φ : ZMod 3 × ZMod 3 →+ ZMod 3 × ZMod 3 :=
    { toFun := fun p => p.1.val • u + p.2.val • v
      map_zero' := by simp
      map_add' := fun p q => by
        change (p.1 + q.1).val • u + (p.2 + q.2).val • v =
          (p.1.val • u + p.2.val • v) + (q.1.val • u + q.2.val • v)
        have h1 : (p.1 + q.1).val • u = p.1.val • u + q.1.val • u := by
          rw [← add_nsmul, ZMod.val_add]
          set m := p.1.val + q.1.val
          have hdiv := Nat.div_add_mod m 3
          conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, h3x u, smul_zero, zero_add]
        have h2 : (p.2 + q.2).val • v = p.2.val • v + q.2.val • v := by
          rw [← add_nsmul, ZMod.val_add]
          set m := p.2.val + q.2.val
          have hdiv := Nat.div_add_mod m 3
          conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, h3x v, smul_zero, zero_add]
        rw [h1, h2]; abel }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h0
    change a.val • u + b.val • v = 0 at h0
    have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := zmod3_cases a
    have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := zmod3_cases b
    have hv0 : (0 : ZMod 3).val = 0 := rfl
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl
    · rfl
    · rw [hv0, hv1, zero_smul, one_smul, zero_add] at h0; exact absurd h0 hv
    · rw [hv0, hv2, zero_smul, zero_add, h2neg] at h0; exact absurd (neg_eq_zero.mp h0) hv
    · rw [hv1, hv0, one_smul, zero_smul, add_zero] at h0; exact absurd h0 hu
    · rw [hv1, one_smul, one_smul] at h0; exact absurd h0 huv0
    · rw [hv1, hv2, one_smul, h2neg, ← sub_eq_add_neg, sub_eq_zero] at h0; exact absurd h0 huv
    · rw [hv2, hv0, zero_smul, add_zero, h2neg] at h0; exact absurd (neg_eq_zero.mp h0) hu
    · rw [hv2, hv1, one_smul, h2neg, neg_add_eq_zero] at h0; exact absurd h0 huv
    · rw [hv2, h2neg u, h2neg v, ← neg_add, neg_eq_zero] at h0; exact absurd h0 huv0
  refine ⟨AddEquiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj), ?_, ?_⟩
  · change (1 : ZMod 3).val • u + (0 : ZMod 3).val • v = u
    rw [show (1 : ZMod 3).val = 1 from rfl, show (0 : ZMod 3).val = 0 from rfl]; simp
  · change (0 : ZMod 3).val • u + (1 : ZMod 3).val • v = v
    rw [show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 3).val = 1 from rfl]; simp

private lemma zmod3_sq_triple_std (c : ZMod 3 × ZMod 3)
    (hc : c ≠ 0) (h1c : (1, 0) + c ≠ 0) (h2c : (0, 1) + c ≠ 0) (h12c : (1, 0) + (0, 1) + c ≠ 0) :
    let S : Finset (ZMod 3 × ZMod 3) :=
      {0, (1, 0), (0, 1), c, (1, 0) + (0, 1), (1, 0) + c, (0, 1) + c, (1, 0) + (0, 1) + c}
    6 ≤ S.card ∧
    (S.card = 6 → ∃ d : ZMod 3 × ZMod 3, d ≠ 0 ∧ d ∈ S ∧ (-d) ∈ S ∧
      (∀ x ∈ S, x + d ∈ S) ∧
      (∀ w : ZMod 3 × ZMod 3, w ≠ 0 → w ≠ d → w ≠ -d → (S ∪ S.image (fun x => w + x)).card = 9)) := by
  have hc_cases : c = (1, 0) ∨ c = (0, 1) ∨ c = (1, 1) ∨ c = (1, 2) ∨ c = (2, 1) := by
    rcases c with ⟨c1, c2⟩
    revert c1 c2 hc h1c h2c h12c; decide
  rcases hc_cases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun _ => ⟨(1, 0), by decide, by decide, by decide, by decide, ?_⟩⟩
    intro w hw0 hwd hwnd; rcases w with ⟨w1, w2⟩; revert w1 w2 hw0 hwd hwnd; decide
  · refine ⟨by decide, fun _ => ⟨(0, 1), by decide, by decide, by decide, by decide, ?_⟩⟩
    intro w hw0 hwd hwnd; rcases w with ⟨w1, w2⟩; revert w1 w2 hw0 hwd hwnd; decide
  · exact ⟨by decide, fun h => absurd h (by decide)⟩
  · exact ⟨by decide, fun h => absurd h (by decide)⟩
  · exact ⟨by decide, fun h => absurd h (by decide)⟩

private lemma zmod3_sq_triple_props (b₁ b₂ b₃ : ZMod 3 × ZMod 3)
    (h1 : b₁ ≠ 0) (h2 : b₂ ≠ 0) (h3 : b₃ ≠ 0)
    (h12 : b₁ + b₂ ≠ 0) (h13 : b₁ + b₃ ≠ 0) (h23 : b₂ + b₃ ≠ 0) (h123 : b₁ + b₂ + b₃ ≠ 0) :
    let S : Finset (ZMod 3 × ZMod 3) := {0, b₁} + {0, b₂} + {0, b₃}
    6 ≤ S.card ∧
    (S.card = 6 → ∃ d : ZMod 3 × ZMod 3, d ≠ 0 ∧ d ∈ S ∧ (-d) ∈ S ∧
      (∀ x ∈ S, x + d ∈ S) ∧
      (∀ w : ZMod 3 × ZMod 3, w ≠ 0 → w ≠ d → w ≠ -d → (S ∪ (w +ᵥ S)).card = 9)) := by
  have h3x : ∀ x : ZMod 3 × ZMod 3, x + x + x = 0 := fun x => by rcases x with ⟨a, b⟩; revert a b; decide
  have hbasis : ∀ (x₁ x₂ x₃ : ZMod 3 × ZMod 3),
      x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 → x₁ ≠ x₂ →
      x₁ + x₂ ≠ 0 → x₁ + x₃ ≠ 0 → x₂ + x₃ ≠ 0 → x₁ + x₂ + x₃ ≠ 0 →
      let S : Finset (ZMod 3 × ZMod 3) := {0, x₁} + {0, x₂} + {0, x₃}
      6 ≤ S.card ∧
      (S.card = 6 → ∃ d : ZMod 3 × ZMod 3, d ≠ 0 ∧ d ∈ S ∧ (-d) ∈ S ∧
        (∀ x ∈ S, x + d ∈ S) ∧
        (∀ w : ZMod 3 × ZMod 3, w ≠ 0 → w ≠ d → w ≠ -d → (S ∪ (w +ᵥ S)).card = 9)) := by
    intro x₁ x₂ x₃ hx1 hx2 hx3 hx12 hx120 hx13 hx23 hx123
    obtain ⟨ψ, hψ1, hψ2⟩ := zmod3_sq_basis_equiv x₁ x₂ hx1 hx2 hx12 hx120
    let c := ψ.symm x₃
    have hψc : ψ c = x₃ := ψ.apply_symm_apply x₃
    have hc : c ≠ 0 := fun h => hx3 (by rw [← hψc, h, map_zero])
    have h1c : (1, 0) + c ≠ 0 := fun h => hx13 (by
      have := congrArg ψ h; rw [map_add, hψ1, hψc, map_zero] at this; exact this)
    have h2c : (0, 1) + c ≠ 0 := fun h => hx23 (by
      have := congrArg ψ h; rw [map_add, hψ2, hψc, map_zero] at this; exact this)
    have h12c : (1, 0) + (0, 1) + c ≠ 0 := fun h => hx123 (by
      have := congrArg ψ h; rw [map_add, map_add, hψ1, hψ2, hψc, map_zero] at this; exact this)
    let T : Finset (ZMod 3 × ZMod 3) :=
      {0, (1, 0), (0, 1), c, (1, 0) + (0, 1), (1, 0) + c, (0, 1) + c, (1, 0) + (0, 1) + c}
    have hST : ({0, x₁} + {0, x₂} + {0, x₃} : Finset (ZMod 3 × ZMod 3)) = T.image ψ := by
      ext z; simp only [Finset.mem_add, mem_image, T, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩, _, rfl | rfl, rfl⟩
        · exact ⟨0, Or.inl rfl, by simp⟩
        · exact ⟨c, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [hψc]⟩
        · exact ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), by simp [hψ2]⟩
        · exact ⟨(0, 1) + c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by simp [hψ2, hψc]⟩
        · exact ⟨(1, 0), Or.inr (Or.inl rfl), by simp [hψ1]⟩
        · exact ⟨(1, 0) + c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by simp [hψ1, hψc]⟩
        · exact ⟨(1, 0) + (0, 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [map_add, hψ1, hψ2, add_zero]⟩
        · exact ⟨(1, 0) + (0, 1) + c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), by rw [map_add, map_add, hψ1, hψ2, hψc]⟩
      · rintro ⟨y, hy, rfl⟩
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by simp⟩, 0, Or.inl rfl, by simp⟩
        · exact ⟨x₁, ⟨x₁, Or.inr rfl, 0, Or.inl rfl, by simp⟩, 0, Or.inl rfl, by simp [hψ1]⟩
        · exact ⟨x₂, ⟨0, Or.inl rfl, x₂, Or.inr rfl, by simp⟩, 0, Or.inl rfl, by simp [hψ2]⟩
        · exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by simp⟩, x₃, Or.inr rfl, by simp [hψc]⟩
        · exact ⟨x₁ + x₂, ⟨x₁, Or.inr rfl, x₂, Or.inr rfl, rfl⟩, 0, Or.inl rfl, by rw [map_add, hψ1, hψ2, add_zero]⟩
        · exact ⟨x₁, ⟨x₁, Or.inr rfl, 0, Or.inl rfl, by simp⟩, x₃, Or.inr rfl, by rw [map_add, hψ1, hψc]⟩
        · exact ⟨x₂, ⟨0, Or.inl rfl, x₂, Or.inr rfl, by simp⟩, x₃, Or.inr rfl, by rw [map_add, hψ2, hψc]⟩
        · exact ⟨x₁ + x₂, ⟨x₁, Or.inr rfl, x₂, Or.inr rfl, rfl⟩, x₃, Or.inr rfl, by rw [map_add, map_add, hψ1, hψ2, hψc]⟩
    obtain ⟨hge6, heq6⟩ := zmod3_sq_triple_std c hc h1c h2c h12c
    dsimp only
    rw [hST, Finset.card_image_of_injective T ψ.injective]
    refine ⟨hge6, fun h6 => ?_⟩
    obtain ⟨d0, hd0, hdT, hndT, hstabT, hcovT⟩ := heq6 h6
    refine ⟨ψ d0, fun h => hd0 (ψ.injective (h.trans (map_zero ψ).symm)),
      mem_image_of_mem ψ hdT, by rw [← map_neg]; exact mem_image_of_mem ψ hndT, ?_, ?_⟩
    · intro x hx; rcases mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [← map_add]; exact mem_image_of_mem ψ (hstabT y hy)
    · intro w hw0 hwd hwnd
      let w0 := ψ.symm w
      have hψw : ψ w0 = w := ψ.apply_symm_apply w
      have hw0' : w0 ≠ 0 := fun h => hw0 (by rw [← hψw, h, map_zero])
      have hwd' : w0 ≠ d0 := fun h => hwd (by rw [← hψw, h])
      have hwnd' : w0 ≠ -d0 := fun h => hwnd (by rw [← hψw, h, map_neg])
      have himg : T.image ψ ∪ (w +ᵥ T.image ψ) = (T ∪ T.image (fun x => w0 + x)).image ψ := by
        ext z; simp only [mem_union, mem_image, Finset.mem_vadd_finset, vadd_eq_add]
        constructor
        · rintro (⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
          · exact ⟨y, Or.inl hy, rfl⟩
          · exact ⟨w0 + y, Or.inr ⟨y, hy, rfl⟩, by rw [map_add, hψw]⟩
        · rintro ⟨y, hy | ⟨u, hu, rfl⟩, rfl⟩
          · exact Or.inl ⟨y, hy, rfl⟩
          · exact Or.inr ⟨ψ u, ⟨u, hu, rfl⟩, by rw [map_add, hψw]⟩
      rw [himg, Finset.card_image_of_injective _ ψ.injective]
      exact hcovT w0 hw0' hwd' hwnd'
  by_cases h12eq : b₁ = b₂
  · have h13ne : b₁ ≠ b₃ := fun h => h123 (by rw [← h12eq, ← h, h3x])
    have hcomm : ({0, b₁} + {0, b₂} + {0, b₃} : Finset (ZMod 3 × ZMod 3)) = {0, b₁} + {0, b₃} + {0, b₂} := by
      rw [add_assoc, add_comm ({0, b₂} : Finset _) {0, b₃}, ← add_assoc]
    dsimp only; rw [hcomm]
    exact hbasis b₁ b₃ b₂ h1 h3 h2 h13ne h13 h12 (by rwa [add_comm]) (by rw [add_assoc, add_comm b₃ b₂, ← add_assoc]; exact h123)
  · exact hbasis b₁ b₂ b₃ h1 h2 h3 h12eq h12 h13 h23 h123

private lemma exp_zmod3_sq : AddMonoid.exponent (ZMod 3 × ZMod 3) = 3 := by
  have hdvd : AddMonoid.exponent (ZMod 3 × ZMod 3) ∣ 3 :=
    AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun y => by
      rcases y with ⟨u, v⟩; revert u v; decide
  have hord : addOrderOf ((1 : ZMod 3), (0 : ZMod 3)) = 3 := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨by decide, fun m hm hpos => ?_⟩
    interval_cases m <;> decide
  have hge : 3 ≤ AddMonoid.exponent (ZMod 3 × ZMod 3) := by
    have h1 := addOrderOf_dvd_of_nsmul_eq_zero
      (AddMonoid.exponent_nsmul_eq_zero ((1 : ZMod 3), (0 : ZMod 3)))
    rw [hord] at h1
    have hpos : 0 < AddMonoid.exponent (ZMod 3 × ZMod 3) := by
      have hG := hasRankLeTwo_zmod_prod 3
      exact (rankLeTwo_params hG).2.1
    exact Nat.le_of_dvd hpos h1
  have hle : AddMonoid.exponent (ZMod 3 × ZMod 3) ≤ 3 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma zmod3_sq_four_cover (b₁ b₂ b₃ b₄ : ZMod 3 × ZMod 3)
    (h0 : 0 ∉ subseqSums ![b₁, b₂, b₃, b₄]) :
    ∀ x : ZMod 3 × ZMod 3, x ≠ 0 → x ∈ subseqSums ![b₁, b₂, b₃, b₄] := by
  intro x hx0
  by_contra hnx
  have h0s := zero_notMem_subseqSums_snoc ![b₁, b₂, b₃, b₄] x h0 hx0 hnx
  have hG : HasRankLeTwo (ZMod 3 × ZMod 3) := hasRankLeTwo_zmod_prod 3
  have hdav := davenport_rankLeTwo hG (Fin.snoc (α := fun _ => ZMod 3 × ZMod 3) ![b₁, b₂, b₃, b₄] (-x)) h0s
  obtain ⟨hd, he, _, hcard, _⟩ := rankLeTwo_params hG
  have hcard9 : Fintype.card (ZMod 3 × ZMod 3) = 9 := by decide
  have hexp3 : AddMonoid.exponent (ZMod 3 × ZMod 3) = 3 := exp_zmod3_sq
  rw [hcard9, hexp3] at hcard
  have hco3 : coExp (ZMod 3 × ZMod 3) = 3 := by omega
  omega

/-- Extract disjoint 2-element blocks from a finset S of size >= 2*m. -/
private lemma exists_disjoint_pairs {ι : Type*} [DecidableEq ι] :
    ∀ (m : ℕ) (S : Finset ι), 2 * m ≤ S.card →
      ∃ (P : Fin m → Finset ι), (∀ i, (P i).card = 2) ∧ (∀ i, P i ⊆ S) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
  intro m
  induction m with
  | zero =>
    intro S _; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro S hS
    have h2 : 1 < S.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    let S' := (S.erase x).erase y
    have hS' : 2 * m ≤ S'.card := by
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), Finset.card_erase_of_mem hx]; omega
    obtain ⟨P', hP'c, hP'sub, hP'disj⟩ := ih S' hS'
    refine ⟨Fin.cons {x, y} P', ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ ?_ i
      · exact Finset.card_pair hxy
      · intro j; exact hP'c j
    · intro i; refine Fin.cases ?_ ?_ i
      · intro z hz; simp only [Fin.cons_zero, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · intro j; exact (hP'sub j).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    · intro i j hij
      refine Fin.cases (fun h => ?_) (fun i' h => ?_) i hij
      · refine Fin.cases (fun h0 => absurd rfl h0) (fun j' _ => ?_) j h
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hzS' := hP'sub j' hz2
        simp only [Fin.cons_zero, mem_insert, mem_singleton] at hz1
        rcases hz1 with hz1 | hz1
        · rw [hz1] at hzS'; exact (Finset.notMem_erase x S) (Finset.erase_subset y _ hzS')
        · rw [hz1] at hzS'; exact (Finset.notMem_erase y _) hzS'
      · refine Fin.cases (fun _ => ?_) (fun j' hij' => ?_) j h
        · rw [Finset.disjoint_right]; intro z hz1 hz2
          have hzS' := hP'sub i' hz2
          simp only [Fin.cons_zero, mem_insert, mem_singleton] at hz1
          rcases hz1 with hz1 | hz1
          · rw [hz1] at hzS'; exact (Finset.notMem_erase x S) (Finset.erase_subset y _ hzS')
          · rw [hz1] at hzS'; exact (Finset.notMem_erase y _) hzS'
        · exact hP'disj i' j' (fun e => hij' (congrArg Fin.succ e))

private lemma zmod2_pair_ne_zero (u : ZMod 2 × ZMod 2) (hu : u ≠ 0) :
    u = (1, 0) ∨ u = (0, 1) ∨ u = (1, 1) := by
  rcases u with ⟨a, b⟩; revert a b hu; decide

private lemma zmod2_pair_add_self (q : ZMod 2 × ZMod 2) : q + q = 0 := by
  rcases q with ⟨a, b⟩; revert a b; decide

private lemma zmod2_pair_span (a b c : ZMod 2 × ZMod 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hc : c ≠ 0) :
    c = a ∨ c = b ∨ c = a + b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  revert a1 a2 b1 b2 c1 c2 ha hb hab hc; decide

private lemma zmod2_four_sum (g : ZMod 2 × ZMod 2 → ℕ) (u x : ZMod 2 × ZMod 2)
    (hu : u ≠ 0) (hx : x ≠ 0) (hux : u ≠ x)
    (h0g : 8 ≤ g (0, 0)) (hug : 9 ≤ g u) (hxg : 6 ≤ g x) (huxg : 6 ≤ g (u + x)) :
    29 ≤ g (0, 0) + g (1, 0) + g (0, 1) + g (1, 1) := by
  have hu3 : u = (1, 0) ∨ u = (0, 1) ∨ u = (1, 1) := zmod2_pair_ne_zero u hu
  have hx3 : x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := zmod2_pair_ne_zero x hx
  rcases hu3 with rfl | rfl | rfl <;> rcases hx3 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hux
    | (try rw [show ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) by decide] at huxg
       try rw [show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1) by decide] at huxg
       try rw [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide] at huxg
       try rw [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) by decide] at huxg
       try rw [show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) by decide] at huxg
       try rw [show ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) by decide] at huxg
       omega)

private lemma zmod2_two_zsmul (q : ZMod 2 × ZMod 2) : (2 : ℤ) • q = 0 := by
  rcases q with ⟨a, b⟩; revert a b; decide

/-- Helper: given 4 disjoint nonempty blocks summing into K = ker(ZMod 6^2 -> ZMod 2^2),
their sums are zero-free in ZMod 3^2 and hence cover all 8 nonzero elements of K. -/
private def toZMod2Pair : ZMod 6 × ZMod 6 →+ ZMod 2 × ZMod 2 where
  toFun p := (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) p.1, ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) p.2)
  map_zero' := by simp
  map_add' p q := by ext <;> simp

private def mulTwoEmb : ZMod 3 × ZMod 3 →+ ZMod 6 × ZMod 6 where
  toFun p := (2 * (p.1.val : ZMod 6), 2 * (p.2.val : ZMod 6))
  map_zero' := by simp
  map_add' p q := by
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    revert p1 p2 q1 q2; decide

private lemma mulTwoEmb_inj : Function.Injective mulTwoEmb := by
  intro p q h
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  revert p1 p2 q1 q2 h; decide

private lemma mulTwoEmb_iff_ker (x : ZMod 6 × ZMod 6) :
    toZMod2Pair x = 0 ↔ ∃ y : ZMod 3 × ZMod 3, mulTwoEmb y = x := by
  rcases x with ⟨x1, x2⟩; revert x1 x2; decide

private lemma zmod2_ker_card9 (r : ZMod 2 × ZMod 2) :
    (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => toZMod2Pair x = r).card = 9 := by
  rcases r with ⟨r1, r2⟩; revert r1 r2; decide

private lemma zmod6_sq_len9_case3 (a : Fin 9 → ZMod 6 × ZMod 6) (h0 : 0 ∉ subseqSums a)
    (B3 : Fin 3 → Finset (Fin 9)) (u1 u2 u3 : Fin 9)
    (hB3ne : ∀ i, (B3 i).Nonempty) (hB3disj : ∀ i j, i ≠ j → Disjoint (B3 i) (B3 j))
    (hB3ker : ∀ i, toZMod2Pair (∑ idx ∈ B3 i, a idx) = 0)
    (hB3u1 : ∀ i, u1 ∉ B3 i) (hB3u2 : ∀ i, u2 ∉ B3 i) (hB3u3 : ∀ i, u3 ∉ B3 i)
    (hu1 : toZMod2Pair (a u1) = (1, 0)) (hu2 : toZMod2Pair (a u2) = (0, 1))
    (hu3 : toZMod2Pair (a u3) = (1, 1)) :
    29 ≤ (subseqSums a).card := by
  classical
  let π := toZMod2Pair
  have h12 : u1 ≠ u2 := fun e => by have := hu1.symm.trans (e ▸ hu2); revert this; decide
  have h13 : u1 ≠ u3 := fun e => by have := hu1.symm.trans (e ▸ hu3); revert this; decide
  have h23 : u2 ≠ u3 := fun e => by have := hu2.symm.trans (e ▸ hu3); revert this; decide
  have hcoset_sum : (subseqSums a).card =
      ((subseqSums a).filter fun x => π x = (0, 0)).card +
      ((subseqSums a).filter fun x => π x = (1, 0)).card +
      ((subseqSums a).filter fun x => π x = (0, 1)).card +
      ((subseqSums a).filter fun x => π x = (1, 1)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := subseqSums a) (f := π) (t := Finset.univ)
      (fun _ _ => mem_univ _)
    have huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h
    omega
  have hker_card9 : (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = (0, 0)).card = 9 :=
    zmod2_ker_card9 (0, 0)
  let B4 : Fin 4 → Finset (Fin 9) := Fin.snoc (α := fun _ => Finset (Fin 9)) B3 {u1, u2, u3}
  have hB4ne : ∀ i, (B4 i).Nonempty := fun i => Fin.lastCases
    (⟨u1, by change u1 ∈ Fin.snoc (α := fun _ => Finset (Fin 9)) B3 {u1, u2, u3} (Fin.last 3); rw [Fin.snoc_last]; simp⟩)
    (fun j => by simp only [B4, Fin.snoc_castSucc]; exact hB3ne j) i
  have hB4disj : ∀ i j, i ≠ j → Disjoint (B4 i) (B4 j) := by
    intro i j hij
    refine Fin.lastCases (fun h => ?_) (fun i' h => ?_) i hij
    · refine Fin.lastCases (fun h0 => absurd rfl h0) (fun j' _ => ?_) j h
      rw [Finset.disjoint_left]; intro z hz hzj
      simp only [B4, Fin.snoc_last, Fin.snoc_castSucc, mem_insert, mem_singleton] at hz hzj
      rcases hz with rfl | rfl | rfl
      · exact hB3u1 j' hzj
      · exact hB3u2 j' hzj
      · exact hB3u3 j' hzj
    · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j h
      · rw [Finset.disjoint_right]; intro z hz hzi
        simp only [B4, Fin.snoc_last, Fin.snoc_castSucc, mem_insert, mem_singleton] at hz hzi
        rcases hz with rfl | rfl | rfl
        · exact hB3u1 i' hzi
        · exact hB3u2 i' hzi
        · exact hB3u3 i' hzi
      · simp only [B4, Fin.snoc_castSucc]
        exact hB3disj i' j' (fun e => hij' (congrArg Fin.castSucc e))
  have htri_sum : ∑ idx ∈ ({u1, u2, u3} : Finset (Fin 9)), a idx = a u1 + a u2 + a u3 := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; abel
  have htri_ker : π (a u1 + a u2 + a u3) = 0 := by
    change toZMod2Pair (a u1 + a u2 + a u3) = 0
    rw [map_add, map_add, hu1, hu2, hu3]; decide
  have hB4ker : ∀ i, π (∑ idx ∈ B4 i, a idx) = 0 := fun i => Fin.lastCases
    (by simp only [B4, Fin.snoc_last, htri_sum]; exact htri_ker)
    (fun j => by simp only [B4, Fin.snoc_castSucc]; exact hB3ker j) i
  choose b4 hb4 using fun i => (mulTwoEmb_iff_ker _).mp (hB4ker i)
  have h0b4 : 0 ∉ subseqSums b4 := by
    intro h0b; rcases (mem_subseqSums_iff b4 0).mp h0b with ⟨I, hIne, hIsum⟩
    have hdisj : (I : Set (Fin 4)).PairwiseDisjoint B4 := fun i _ j _ hij => hB4disj i j hij
    have hsum0 : ∑ idx ∈ I.biUnion B4, a idx = 0 := by
      rw [Finset.sum_biUnion hdisj]
      calc ∑ i ∈ I, ∑ idx ∈ B4 i, a idx = ∑ i ∈ I, mulTwoEmb (b4 i) := Finset.sum_congr rfl fun i _ => (hb4 i).symm
        _ = mulTwoEmb (∑ i ∈ I, b4 i) := (map_sum mulTwoEmb _ _).symm
        _ = 0 := by rw [hIsum, map_zero]
    rcases hIne with ⟨i₀, hi₀⟩; rcases hB4ne i₀ with ⟨idx₀, hidx₀⟩
    exact h0 ((mem_subseqSums_iff a 0).mpr ⟨I.biUnion B4, ⟨idx₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hidx₀⟩⟩, hsum0⟩)
  -- Cover all 8 nonzero elements of ker π via zmod3_sq_four_cover
  have hc0 : 8 ≤ ((subseqSums a).filter fun x => π x = (0, 0)).card := by
    have h0b4' : 0 ∉ subseqSums ![b4 0, b4 1, b4 2, b4 3] := by
      have : ![b4 0, b4 1, b4 2, b4 3] = b4 := by funext i; fin_cases i <;> rfl
      rwa [this]
    have hsub : (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = (0, 0)).erase 0 ⊆
        (subseqSums a).filter fun x => π x = (0, 0) := by
      intro x hx
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
      have hxπ : π x = 0 := (mem_filter.mp (Finset.mem_of_mem_erase hx)).2
      obtain ⟨y, hy⟩ := (mulTwoEmb_iff_ker x).mp hxπ
      have hy0 : y ≠ 0 := fun e => hx0 (hy.symm.trans (e ▸ map_zero mulTwoEmb))
      have hymem := zmod3_sq_four_cover (b4 0) (b4 1) (b4 2) (b4 3) h0b4' y hy0
      have : ![b4 0, b4 1, b4 2, b4 3] = b4 := by funext i; fin_cases i <;> rfl
      rw [this] at hymem
      rcases (mem_subseqSums_iff b4 y).mp hymem with ⟨I, hIne, hIsum⟩
      have hdisj : (I : Set (Fin 4)).PairwiseDisjoint B4 := fun i _ j _ hij => hB4disj i j hij
      rcases hIne with ⟨i₀, hi₀⟩; rcases hB4ne i₀ with ⟨idx₀, hidx₀⟩
      refine mem_filter.mpr ⟨(mem_subseqSums_iff a x).mpr
        ⟨I.biUnion B4, ⟨idx₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hidx₀⟩⟩, ?_⟩, hxπ⟩
      rw [Finset.sum_biUnion hdisj]
      calc ∑ i ∈ I, ∑ idx ∈ B4 i, a idx = ∑ i ∈ I, mulTwoEmb (b4 i) := Finset.sum_congr rfl fun i _ => (hb4 i).symm
        _ = mulTwoEmb (∑ i ∈ I, b4 i) := (map_sum mulTwoEmb _ _).symm
        _ = x := by rw [hIsum, hy]
    have h0mem : (0 : ZMod 6 × ZMod 6) ∈ Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = (0, 0) :=
      mem_filter.mpr ⟨mem_univ _, map_zero π⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h0mem, hker_card9] at hc
    exact hc
  let b0 := b4 0; let b1 := b4 1; let b2 := b4 2; let b3 := b4 3
  have hzf3 : b0 ≠ 0 ∧ b1 ≠ 0 ∧ b2 ≠ 0 ∧
      b0 + b1 ≠ 0 ∧ b0 + b2 ≠ 0 ∧ b1 + b2 ≠ 0 ∧ b0 + b1 + b2 ≠ 0 := by
    have hm : ∀ (I : Finset (Fin 4)), I.Nonempty → ∑ i ∈ I, b4 i ≠ 0 := fun I hI h =>
      h0b4 ((mem_subseqSums_iff b4 0).mpr ⟨I, hI, h⟩)
    refine ⟨by simpa using hm {0} ⟨0, by simp⟩, by simpa using hm {1} ⟨1, by simp⟩,
      by simpa using hm {2} ⟨2, by simp⟩,
      by simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] using hm {0, 1} ⟨0, by simp⟩,
      by simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)] using hm {0, 2} ⟨0, by simp⟩,
      by simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using hm {1, 2} ⟨1, by simp⟩, ?_⟩
    have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), b4 i = b0 + b1 + b2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; abel
    exact hsum ▸ hm {0, 1, 2} ⟨0, by simp⟩
  obtain ⟨hS_ge6, hS_eq6⟩ := zmod3_sq_triple_props b0 b1 b2
    hzf3.1 hzf3.2.1 hzf3.2.2.1 hzf3.2.2.2.1 hzf3.2.2.2.2.1 hzf3.2.2.2.2.2.1 hzf3.2.2.2.2.2.2
  let S : Finset (ZMod 3 × ZMod 3) := {0, b0} + {0, b1} + {0, b2}
  have hS_rep : ∀ s ∈ S, ∃ I : Finset (Fin 3), ∑ i ∈ I, b4 i.castSucc = s := by
    intro s hs
    rcases Finset.mem_add.mp hs with ⟨s12, hs12, s3, hs3, rfl⟩
    rcases Finset.mem_add.mp hs12 with ⟨s1, hs1, s2, hs2, rfl⟩
    simp only [mem_insert, mem_singleton] at hs1 hs2 hs3
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
    · exact ⟨∅, by simp⟩
    · exact ⟨{2}, by simp [b2]⟩
    · exact ⟨{1}, by simp [b1]⟩
    · exact ⟨{1, 2}, by rw [Finset.sum_pair (by decide)]; simp [b1, b2]⟩
    · exact ⟨{0}, by simp [b0]⟩
    · exact ⟨{0, 2}, by rw [Finset.sum_pair (by decide)]; simp [b0, b2]⟩
    · exact ⟨{0, 1}, by rw [Finset.sum_pair (by decide)]; simp [b0, b1]⟩
    · exact ⟨{0, 1, 2}, by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [b0, b1, b2]; abel⟩
  have hS_in_coset : ∀ (W : Finset (Fin 9)) (w : ZMod 6 × ZMod 6) (q : ZMod 2 × ZMod 2),
      W ⊆ {u1, u2, u3} → W.Nonempty → ∑ idx ∈ W, a idx = w → π w = q →
      S.image (fun s => w + mulTwoEmb s) ⊆ (subseqSums a).filter fun z => π z = q := by
    intro W w q hWsub hWne hWsum hπw z hz
    rcases mem_image.mp hz with ⟨s, hs, rfl⟩
    obtain ⟨I, rfl⟩ := hS_rep s hs
    have hdisjB : (I : Set (Fin 3)).PairwiseDisjoint B3 := fun i _ j _ hij => hB3disj i j hij
    have hdisjW : Disjoint W (I.biUnion B3) := by
      rw [Finset.disjoint_left]; intro y hyW hyU
      rcases Finset.mem_biUnion.mp hyU with ⟨i, _, hyi⟩
      have hy3 := hWsub hyW
      simp only [mem_insert, mem_singleton] at hy3
      rcases hy3 with rfl | rfl | rfl
      · exact hB3u1 i hyi
      · exact hB3u2 i hyi
      · exact hB3u3 i hyi
    have hker_sum : toZMod2Pair (mulTwoEmb (∑ i ∈ I, b4 i.castSucc)) = 0 := (mulTwoEmb_iff_ker _).mpr ⟨_, rfl⟩
    refine mem_filter.mpr ⟨(mem_subseqSums_iff a _).mpr
      ⟨W ∪ I.biUnion B3, hWne.mono Finset.subset_union_left, ?_⟩, ?_⟩
    · rw [Finset.sum_union hdisjW, hWsum, Finset.sum_biUnion hdisjB, map_sum mulTwoEmb]
      exact congrArg (w + ·) (Finset.sum_congr rfl fun i _ => by
        have h := (hb4 i.castSucc).symm; simp only [B4, Fin.snoc_castSucc] at h; exact h)
    · exact calc toZMod2Pair (w + mulTwoEmb (∑ i ∈ I, b4 i.castSucc))
          = toZMod2Pair w + toZMod2Pair (mulTwoEmb (∑ i ∈ I, b4 i.castSucc)) := map_add toZMod2Pair _ _
        _ = q + 0 := by rw [show toZMod2Pair w = q from hπw, hker_sum]
        _ = q := add_zero q
  have hc1_ge : S.card ≤ ((subseqSums a).filter fun z => π z = (1, 0)).card := by
    have h := Finset.card_le_card (hS_in_coset {u1} (a u1) (1, 0) (by simp) ⟨u1, by simp⟩ (by simp) hu1)
    rwa [Finset.card_image_of_injective _ (fun s₁ s₂ h => mulTwoEmb_inj (add_left_cancel h))] at h
  have hc2_ge : S.card ≤ ((subseqSums a).filter fun z => π z = (0, 1)).card := by
    have h := Finset.card_le_card (hS_in_coset {u2} (a u2) (0, 1) (by simp) ⟨u2, by simp⟩ (by simp) hu2)
    rwa [Finset.card_image_of_injective _ (fun s₁ s₂ h => mulTwoEmb_inj (add_left_cancel h))] at h
  have hc3_ge : S.card ≤ ((subseqSums a).filter fun z => π z = (1, 1)).card := by
    have h := Finset.card_le_card (hS_in_coset {u3} (a u3) (1, 1) (by simp) ⟨u3, by simp⟩ (by simp) hu3)
    rwa [Finset.card_image_of_injective _ (fun s₁ s₂ h => mulTwoEmb_inj (add_left_cancel h))] at h
  change 6 ≤ S.card at hS_ge6
  by_cases hS7 : 7 ≤ S.card
  · rw [hcoset_sum]; omega
  · have hS6 : S.card = 6 := by omega
    obtain ⟨d, hd0, hdS, hndS, _, hcover9⟩ := hS_eq6 hS6
    have hb3_nz : b3 ≠ 0 := fun e => h0b4 ((mem_subseqSums_iff b4 0).mpr ⟨{3}, ⟨3, by simp⟩, by simpa [b3] using e⟩)
    have hb3_ne_d : b3 ≠ d := by
      intro heq
      obtain ⟨I, hIeq⟩ := hS_rep (-d) hndS
      have hnot3 : (Fin.last 3) ∉ I.image Fin.castSucc := by
        simp only [mem_image, not_exists, not_and]; intro j _; exact Fin.castSucc_ne_last j
      apply h0b4
      refine (mem_subseqSums_iff b4 0).mpr ⟨insert (Fin.last 3) (I.image Fin.castSucc),
        Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.sum_insert hnot3, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h), hIeq]
      change b3 + (-d) = 0; rw [heq, add_neg_cancel]
    have hb3_ne_nd : b3 ≠ -d := by
      intro heq
      obtain ⟨I, hIeq⟩ := hS_rep d hdS
      have hnot3 : (Fin.last 3) ∉ I.image Fin.castSucc := by
        simp only [mem_image, not_exists, not_and]; intro j _; exact Fin.castSucc_ne_last j
      apply h0b4
      refine (mem_subseqSums_iff b4 0).mpr ⟨insert (Fin.last 3) (I.image Fin.castSucc),
        Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.sum_insert hnot3, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h), hIeq]
      change b3 + d = 0; rw [heq, neg_add_cancel]
    have hker_d1 : π (a u2 + a u3 - a u1) = 0 := by
      change toZMod2Pair (a u2 + a u3 - a u1) = 0; rw [map_sub, map_add, hu1, hu2, hu3]; decide
    have hker_d2 : π (a u1 + a u3 - a u2) = 0 := by
      change toZMod2Pair (a u1 + a u3 - a u2) = 0; rw [map_sub, map_add, hu1, hu2, hu3]; decide
    have hker_d3 : π (a u1 + a u2 - a u3) = 0 := by
      change toZMod2Pair (a u1 + a u2 - a u3) = 0; rw [map_sub, map_add, hu1, hu2, hu3]; decide
    obtain ⟨w1, hw1⟩ := (mulTwoEmb_iff_ker _).mp hker_d1
    obtain ⟨w2, hw2⟩ := (mulTwoEmb_iff_ker _).mp hker_d2
    obtain ⟨w3, hw3⟩ := (mulTwoEmb_iff_ker _).mp hker_d3
    have hw_sum : w1 + w2 + w3 = b3 := by
      apply mulTwoEmb_inj
      rw [map_add, map_add, hw1, hw2, hw3]
      have hb3eq : mulTwoEmb b3 = a u1 + a u2 + a u3 := by
        have h := hb4 (Fin.last 3)
        simp only [B4, Fin.snoc_last, htri_sum] at h
        exact h
      rw [hb3eq]; abel
    have hex_out : (w1 ≠ 0 ∧ w1 ≠ d ∧ w1 ≠ -d) ∨ (w2 ≠ 0 ∧ w2 ≠ d ∧ w2 ≠ -d) ∨ (w3 ≠ 0 ∧ w3 ≠ d ∧ w3 ≠ -d) := by
      by_contra hall
      have hcl : ∀ x y : ZMod 3 × ZMod 3, (x = 0 ∨ x = d ∨ x = -d) → (y = 0 ∨ y = d ∨ y = -d) →
          (x + y = 0 ∨ x + y = d ∨ x + y = -d) := by
        intro x y hx hy
        have h2d : d + d = -d := zmod3_sq_add_self d
        have h2nd : -d + -d = d := zmod3_sq_neg_add_neg d
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · left; simp
        · right; left; simp
        · right; right; simp
        · right; left; simp
        · right; right; exact h2d
        · left; exact add_neg_cancel _
        · right; right; simp
        · left; exact neg_add_cancel _
        · right; left; exact h2nd
      have h1 : w1 = 0 ∨ w1 = d ∨ w1 = -d := by
        by_contra h; exact hall (Or.inl ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr e))⟩)
      have h2 : w2 = 0 ∨ w2 = d ∨ w2 = -d := by
        by_contra h; exact hall (Or.inr (Or.inl ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr e))⟩))
      have h3 : w3 = 0 ∨ w3 = d ∨ w3 = -d := by
        by_contra h; exact hall (Or.inr (Or.inr ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr e))⟩))
      have hsum_in := hcl _ _ (hcl _ _ h1 h2) h3
      rw [hw_sum] at hsum_in
      rcases hsum_in with h | h | h
      · exact hb3_nz h
      · exact hb3_ne_d h
      · exact hb3_ne_nd h
    have hboost : ∀ (W1 W2 : Finset (Fin 9)) (v1 v2 : ZMod 6 × ZMod 6) (q : ZMod 2 × ZMod 2)
        (w : ZMod 3 × ZMod 3),
        W1 ⊆ {u1, u2, u3} → W1.Nonempty → ∑ idx ∈ W1, a idx = v1 → π v1 = q →
        W2 ⊆ {u1, u2, u3} → W2.Nonempty → ∑ idx ∈ W2, a idx = v2 → π v2 = q →
        mulTwoEmb w = v2 - v1 → w ≠ 0 → w ≠ d → w ≠ -d →
        9 ≤ ((subseqSums a).filter fun z => π z = q).card := by
      intro W1 W2 v1 v2 q w hW1s hW1ne hW1eq hπ1 hW2s hW2ne hW2eq hπ2 hweq hw0 hwd hwnd
      have hsub1 := hS_in_coset W1 v1 q hW1s hW1ne hW1eq hπ1
      have hsub2 := hS_in_coset W2 v2 q hW2s hW2ne hW2eq hπ2
      have hsubU : (S ∪ (w +ᵥ S)).image (fun s => v1 + mulTwoEmb s) ⊆
          (subseqSums a).filter fun z => π z = q := by
        intro z hz; rcases mem_image.mp hz with ⟨s, hs, rfl⟩
        rcases mem_union.mp hs with hs1 | hs2
        · exact hsub1 (mem_image_of_mem _ hs1)
        · rcases Finset.mem_vadd_finset.mp hs2 with ⟨s', hs', rfl⟩
          have heq : v1 + mulTwoEmb (w +ᵥ s') = v2 + mulTwoEmb s' := by
            rw [vadd_eq_add, map_add, hweq]; abel
          rw [heq]; exact hsub2 (mem_image_of_mem _ hs')
      have hinj : Function.Injective (fun s => v1 + mulTwoEmb s) :=
        fun s₁ s₂ h => mulTwoEmb_inj (add_left_cancel h)
      have hc := Finset.card_le_card hsubU
      rw [Finset.card_image_of_injective _ hinj, hcover9 w hw0 hwd hwnd] at hc
      exact hc
    rcases hex_out with ⟨hw0, hwd, hwnd⟩ | ⟨hw0, hwd, hwnd⟩ | ⟨hw0, hwd, hwnd⟩
    · have hc1_9 := hboost {u1} {u2, u3} (a u1) (a u2 + a u3) (1, 0) w1
        (by simp) ⟨u1, by simp⟩ (by simp) hu1
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp)
        ⟨u2, by simp⟩ (Finset.sum_pair h23)
        (by change toZMod2Pair (a u2 + a u3) = (1, 0); rw [map_add, hu2, hu3]; decide)
        hw1 hw0 hwd hwnd
      rw [hcoset_sum]; omega
    · have hc2_9 := hboost {u2} {u1, u3} (a u2) (a u1 + a u3) (0, 1) w2
        (by simp) ⟨u2, by simp⟩ (by simp) hu2
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp)
        ⟨u1, by simp⟩ (Finset.sum_pair h13)
        (by change toZMod2Pair (a u1 + a u3) = (0, 1); rw [map_add, hu1, hu3]; decide)
        hw2 hw0 hwd hwnd
      rw [hcoset_sum]; omega
    · have hc3_9 := hboost {u3} {u1, u2} (a u3) (a u1 + a u2) (1, 1) w3
        (by simp) ⟨u3, by simp⟩ (by simp) hu3
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp)
        ⟨u1, by simp⟩ (Finset.sum_pair h12)
        (by change toZMod2Pair (a u1 + a u2) = (1, 1); rw [map_add, hu1, hu2]; decide)
        hw3 hw0 hwd hwnd
      rw [hcoset_sum]; omega

/-- Clean quotient proof of the ZMod 6 x ZMod 6, length 9 case: |subseqSums a| >= 29. -/
lemma zmod6_sq_len9 (a : Fin 9 → ZMod 6 × ZMod 6) (h0 : 0 ∉ subseqSums a) :
    29 ≤ (subseqSums a).card := by
  classical
  let π := toZMod2Pair
  -- Helper: from k disjoint nonempty blocks summing into ker π, produce a zero-free Fin k -> ZMod 3^2
  have hblocks_zf : ∀ {k : ℕ} (B : Fin k → Finset (Fin 9)),
      (∀ i, (B i).Nonempty) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, π (∑ idx ∈ B i, a idx) = 0) →
      ∃ b : Fin k → ZMod 3 × ZMod 3,
        (∀ i, mulTwoEmb (b i) = ∑ idx ∈ B i, a idx) ∧ 0 ∉ subseqSums b := by
    intro k B hBne hBdisj hBker
    choose b hb using fun i => (mulTwoEmb_iff_ker _).mp (hBker i)
    refine ⟨b, hb, fun h0b => ?_⟩
    rcases (mem_subseqSums_iff b 0).mp h0b with ⟨I, hIne, hIsum⟩
    have hdisj : (I : Set (Fin k)).PairwiseDisjoint B := fun i _ j _ hij => hBdisj i j hij
    have hsum0 : ∑ idx ∈ I.biUnion B, a idx = 0 := by
      rw [Finset.sum_biUnion hdisj]
      calc ∑ i ∈ I, ∑ idx ∈ B i, a idx = ∑ i ∈ I, mulTwoEmb (b i) := Finset.sum_congr rfl fun i _ => (hb i).symm
        _ = mulTwoEmb (∑ i ∈ I, b i) := (map_sum mulTwoEmb _ _).symm
        _ = mulTwoEmb 0 := by rw [hIsum]
        _ = 0 := map_zero mulTwoEmb
    rcases hIne with ⟨i₀, hi₀⟩
    rcases hBne i₀ with ⟨idx₀, hidx₀⟩
    exact h0 ((mem_subseqSums_iff a 0).mpr ⟨I.biUnion B, ⟨idx₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hidx₀⟩⟩, hsum0⟩)
  -- No 5 disjoint nonempty blocks can all sum into ker π (since D(ZMod 3^2) = 5)
  have hno5 : ∀ (B : Fin 5 → Finset (Fin 9)),
      (∀ i, (B i).Nonempty) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, π (∑ idx ∈ B i, a idx) = 0) → False := by
    intro B hBne hBdisj hBker
    obtain ⟨b, _, h0b⟩ := hblocks_zf B hBne hBdisj hBker
    have hG3 : HasRankLeTwo (ZMod 3 × ZMod 3) := hasRankLeTwo_zmod_prod 3
    have hdav := davenport_rankLeTwo hG3 b h0b
    obtain ⟨hd, he, _, hcard, _⟩ := rankLeTwo_params hG3
    have hcard9 : Fintype.card (ZMod 3 × ZMod 3) = 9 := by decide
    have hexp3 : AddMonoid.exponent (ZMod 3 × ZMod 3) = 3 := exp_zmod3_sq
    rw [hcard9, hexp3] at hcard; omega
  -- Helper: given 4 disjoint blocks in ker π, every element of ker π is a subset sum (including 0) of their union!
  have h4_cover : ∀ (B : Fin 4 → Finset (Fin 9)),
      (∀ i, (B i).Nonempty) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, π (∑ idx ∈ B i, a idx) = 0) →
      (∀ x : ZMod 6 × ZMod 6, π x = 0 → x ≠ 0 →
        ∃ J ⊆ Finset.univ.biUnion B, J.Nonempty ∧ ∑ idx ∈ J, a idx = x) ∧
      (∀ x : ZMod 6 × ZMod 6, π x = 0 →
        ∃ J ⊆ Finset.univ.biUnion B, ∑ idx ∈ J, a idx = x) := by
    intro B hBne hBdisj hBker
    obtain ⟨b, hb, h0b⟩ := hblocks_zf B hBne hBdisj hBker
    have hbe : b = ![b 0, b 1, b 2, b 3] := by funext i; fin_cases i <;> rfl
    have hcov := zmod3_sq_four_cover (b 0) (b 1) (b 2) (b 3) (hbe ▸ h0b)
    have h1 : ∀ x : ZMod 6 × ZMod 6, π x = 0 → x ≠ 0 →
        ∃ J ⊆ Finset.univ.biUnion B, J.Nonempty ∧ ∑ idx ∈ J, a idx = x := by
      intro x hxπ hx0
      obtain ⟨y, rfl⟩ := (mulTwoEmb_iff_ker x).mp hxπ
      have hy0 : y ≠ 0 := fun hy => hx0 (by rw [hy, map_zero])
      have hy_mem := hcov y hy0
      rw [← hbe] at hy_mem
      rcases (mem_subseqSums_iff b y).mp hy_mem with ⟨I, hIne, hIsum⟩
      have hdisj : (I : Set (Fin 4)).PairwiseDisjoint B := fun i _ j _ hij => hBdisj i j hij
      rcases hIne with ⟨i₀, hi₀⟩; rcases hBne i₀ with ⟨idx₀, hidx₀⟩
      refine ⟨I.biUnion B, Finset.biUnion_subset_biUnion_of_subset_left B (Finset.subset_univ I),
        ⟨idx₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hidx₀⟩⟩, ?_⟩
      rw [Finset.sum_biUnion hdisj]
      calc ∑ i ∈ I, ∑ idx ∈ B i, a idx = ∑ i ∈ I, mulTwoEmb (b i) := Finset.sum_congr rfl fun i _ => (hb i).symm
        _ = mulTwoEmb (∑ i ∈ I, b i) := (map_sum mulTwoEmb _ _).symm
        _ = mulTwoEmb y := by rw [hIsum]
    refine ⟨h1, fun x hxπ => ?_⟩
    by_cases hx0 : x = 0
    · exact ⟨∅, Finset.empty_subset _, by simp [hx0]⟩
    · obtain ⟨J, hJsub, _, hJeq⟩ := h1 x hxπ hx0
      exact ⟨J, hJsub, hJeq⟩
  -- Coset cardinality helper: sum over 4 cosets of ker π in ZMod 2 × ZMod 2
  have hcoset_sum : (subseqSums a).card =
      ((subseqSums a).filter fun x => π x = (0, 0)).card +
      ((subseqSums a).filter fun x => π x = (1, 0)).card +
      ((subseqSums a).filter fun x => π x = (0, 1)).card +
      ((subseqSums a).filter fun x => π x = (1, 1)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => mem_univ _)]
    have huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
    rw [huniv]; simp [Finset.sum_insert, add_assoc]
  have hker_card9 : (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = (0, 0)).card = 9 := by decide
  have hshift_coset : ∀ (U : Finset (Fin 9)) (u : ZMod 6 × ZMod 6) (q : ZMod 2 × ZMod 2),
      (∀ x : ZMod 6 × ZMod 6, π x = 0 → ∃ J ⊆ U, ∑ idx ∈ J, a idx = x) →
      (∃ W : Finset (Fin 9), Disjoint W U ∧ W.Nonempty ∧ ∑ idx ∈ W, a idx = u) →
      π u = q →
      9 ≤ ((subseqSums a).filter fun x => π x = q).card := by
    intro U u q hU ⟨W, hWU, hWne, hWsum⟩ hπu
    have hsub : (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = (0, 0)).image (fun x => u + x) ⊆
        (subseqSums a).filter fun x => π x = q := by
      intro z hz
      rcases mem_image.mp hz with ⟨x, hx, rfl⟩
      have hxπ : π x = 0 := (mem_filter.mp hx).2
      obtain ⟨J, hJU, hJeq⟩ := hU x hxπ
      have hdisj : Disjoint W J := Finset.disjoint_of_subset_right hJU hWU
      refine mem_filter.mpr ⟨(mem_subseqSums_iff a _).mpr
        ⟨W ∪ J, hWne.mono Finset.subset_union_left, by rw [Finset.sum_union hdisj, hWsum, hJeq]⟩, ?_⟩
      rw [map_add, hπu, hxπ, add_zero]
    calc 9 = (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = (0, 0)).card := hker_card9.symm
      _ = ((Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = (0, 0)).image (fun x => u + x)).card :=
          (Finset.card_image_of_injective _ (add_right_injective u)).symm
      _ ≤ ((subseqSums a).filter fun x => π x = q).card := Finset.card_le_card hsub
  have hcoset0_ge8 : ∀ (U : Finset (Fin 9)),
      (∀ x : ZMod 6 × ZMod 6, π x = 0 → x ≠ 0 → ∃ J ⊆ U, J.Nonempty ∧ ∑ idx ∈ J, a idx = x) →
      8 ≤ ((subseqSums a).filter fun x => π x = (0, 0)).card := by
    intro U hU
    have hsub : (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = (0, 0)).erase 0 ⊆
        (subseqSums a).filter fun x => π x = (0, 0) := by
      intro x hx
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
      have hxπ : π x = 0 := (mem_filter.mp (Finset.mem_of_mem_erase hx)).2
      obtain ⟨J, _, hJne, hJeq⟩ := hU x hxπ hx0
      exact mem_filter.mpr ⟨(mem_subseqSums_iff a x).mpr ⟨J, hJne, hJeq⟩, hxπ⟩
    have h0mem : (0 : ZMod 6 × ZMod 6) ∈ Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = (0, 0) :=
      mem_filter.mpr ⟨mem_univ _, map_zero π⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h0mem, hker_card9] at hc
    exact hc
  -- Partition Fin 9 by π (a i)
  let I0 := Finset.univ.filter fun i : Fin 9 => π (a i) = (0, 0)
  let I1 := Finset.univ.filter fun i : Fin 9 => π (a i) = (1, 0)
  let I2 := Finset.univ.filter fun i : Fin 9 => π (a i) = (0, 1)
  let I3 := Finset.univ.filter fun i : Fin 9 => π (a i) = (1, 1)
  have hpart9 : I0.card + I1.card + I2.card + I3.card = 9 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 9)))
      (f := fun i => π (a i)) (t := Finset.univ) (fun _ _ => mem_univ _)
    have huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at h
    change 9 = I0.card + (I1.card + (I2.card + I3.card)) at h
    omega
  -- Extract max disjoint blocks from I0 (singletons), I1/I2/I3 (pairs), plus optional triple if all odd!
  let m0 := I0.card
  let m1 := I1.card / 2
  let m2 := I2.card / 2
  let m3 := I3.card / 2
  let mt := if I1.card % 2 = 1 ∧ I2.card % 2 = 1 ∧ I3.card % 2 = 1 then 1 else 0
  have hdisj_I : Pairwise (fun p q : Fin 4 =>
      Disjoint (![I0, I1, I2, I3] p) (![I0, I1, I2, I3] q)) := by
    intro p q hpq
    rw [Finset.disjoint_left]; intro i hi1 hi2
    fin_cases p <;> fin_cases q <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi1 hi2
    all_goals first
      | exact hpq rfl
      | (have e1 := (mem_filter.mp hi1).2; have e2 := (mem_filter.mp hi2).2
         have e12 := e1.symm.trans e2; revert e12; decide)
  -- Helper: any 2-element subset of I1, I2, or I3 sums into ker π
  have hpair_ker : ∀ (q : ZMod 2 × ZMod 2) (P : Finset (Fin 9)),
      P.card = 2 → (∀ i ∈ P, π (a i) = q) → π (∑ i ∈ P, a i) = 0 := by
    intro q P hPc hPq
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPc
    rw [Finset.sum_pair hxy, map_add, hPq x (by simp), hPq y (by simp)]
    exact zmod2_pair_add_self q
  -- Build a list of m0 + m1 + m2 + m3 + mt disjoint nonempty blocks in ker π!
  have hblocks_le4 : m0 + m1 + m2 + m3 + mt ≤ 4 := by
    obtain ⟨P1, hP1c, hP1s, hP1d⟩ := exists_disjoint_pairs m1 I1 (by omega)
    obtain ⟨P2, hP2c, hP2s, hP2d⟩ := exists_disjoint_pairs m2 I2 (by omega)
    obtain ⟨P3, hP3c, hP3s, hP3d⟩ := exists_disjoint_pairs m3 I3 (by omega)
    let e0 : Fin m0 ≃ {i : Fin 9 // i ∈ I0} := (Fintype.equivFinOfCardEq (Fintype.card_coe I0)).symm
    let B0 : Fin m0 → Finset (Fin 9) := fun i => {(e0 i).1}
    -- Build combined block list
    let L0 : List (Finset (Fin 9)) := (List.finRange m0).map B0
    let L1 : List (Finset (Fin 9)) := (List.finRange m1).map P1
    let L2 : List (Finset (Fin 9)) := (List.finRange m2).map P2
    let L3 : List (Finset (Fin 9)) := (List.finRange m3).map P3
    have hrem_ex : ∀ (m : ℕ) (S : Finset (Fin 9)) (P : Fin m → Finset (Fin 9)),
        (∀ i, (P i).card = 2) → (∀ i, P i ⊆ S) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
        2 * m < S.card → ∃ u ∈ S, ∀ i, u ∉ P i := by
      intro m S P hPc hPs hPd hlt
      let U := Finset.univ.biUnion P
      have hUsub : U ⊆ S := Finset.biUnion_subset.mpr fun i _ => hPs i
      have hUcard : U.card = 2 * m := by
        rw [Finset.card_biUnion (fun i _ j _ hij => hPd i j hij)]
        simp [hPc, mul_comm]
      have hne : (S \ U).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hUsub, hUcard]; omega)
      rcases hne with ⟨u, hu⟩
      rcases mem_sdiff.mp hu with ⟨huS, huU⟩
      exact ⟨u, huS, fun i hi => huU (Finset.mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)⟩
    let Lt : List (Finset (Fin 9)) :=
      if hodd : I1.card % 2 = 1 ∧ I2.card % 2 = 1 ∧ I3.card % 2 = 1 then
        let u1 := (hrem_ex m1 I1 P1 hP1c hP1s hP1d (by omega)).choose
        let u2 := (hrem_ex m2 I2 P2 hP2c hP2s hP2d (by omega)).choose
        let u3 := (hrem_ex m3 I3 P3 hP3c hP3s hP3d (by omega)).choose
        [{u1, u2, u3}]
      else []
    let L : List (Finset (Fin 9)) := L0 ++ L1 ++ L2 ++ L3 ++ Lt
    have hLlen : L.length = m0 + m1 + m2 + m3 + mt := by
      simp only [L, L0, L1, L2, L3, Lt, mt, List.length_append, List.length_map, List.length_finRange]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    by_contra hge5
    have h5le : 5 ≤ L.length := by omega
    let B5 : Fin 5 → Finset (Fin 9) := fun i => L[i.val]'(lt_of_lt_of_le i.isLt h5le)
    -- Every element of L is nonempty, sums to ker π, and L is pairwise disjoint
    have hL_props : (∀ s ∈ L, s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0) ∧ L.Pairwise Disjoint := by
      have h0_sub : ∀ s ∈ L0, s ⊆ I0 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
        intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        refine ⟨Finset.singleton_subset_iff.mpr (e0 i).2, ⟨(e0 i).1, by simp [B0]⟩, ?_⟩
        change π (∑ idx ∈ {(e0 i).1}, a idx) = 0
        rw [Finset.sum_singleton]; exact (mem_filter.mp (e0 i).2).2
      have h1_sub : ∀ s ∈ L1, s ⊆ I1 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
        intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        refine ⟨hP1s i, Finset.card_pos.mp (by rw [hP1c i]; omega),
          hpair_ker (1, 0) (P1 i) (hP1c i) (fun idx hidx => (mem_filter.mp (hP1s i hidx)).2)⟩
      have h2_sub : ∀ s ∈ L2, s ⊆ I2 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
        intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        refine ⟨hP2s i, Finset.card_pos.mp (by rw [hP2c i]; omega),
          hpair_ker (0, 1) (P2 i) (hP2c i) (fun idx hidx => (mem_filter.mp (hP2s i hidx)).2)⟩
      have h3_sub : ∀ s ∈ L3, s ⊆ I3 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
        intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        refine ⟨hP3s i, Finset.card_pos.mp (by rw [hP3c i]; omega),
          hpair_ker (1, 1) (P3 i) (hP3c i) (fun idx hidx => (mem_filter.mp (hP3s i hidx)).2)⟩
      have ht_prop : ∀ s ∈ Lt, s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 ∧
          (∀ t ∈ L0, Disjoint t s) ∧ (∀ t ∈ L1, Disjoint t s) ∧
          (∀ t ∈ L2, Disjoint t s) ∧ (∀ t ∈ L3, Disjoint t s) := by
        intro s hs
        by_cases hodd : I1.card % 2 = 1 ∧ I2.card % 2 = 1 ∧ I3.card % 2 = 1
        · simp only [Lt, dif_pos hodd, List.mem_singleton] at hs
          subst hs
          set hu1 := (hrem_ex m1 I1 P1 hP1c hP1s hP1d (by omega)).choose_spec
          set hu2 := (hrem_ex m2 I2 P2 hP2c hP2s hP2d (by omega)).choose_spec
          set hu3 := (hrem_ex m3 I3 P3 hP3c hP3s hP3d (by omega)).choose_spec
          set u1 := (hrem_ex m1 I1 P1 hP1c hP1s hP1d (by omega)).choose
          set u2 := (hrem_ex m2 I2 P2 hP2c hP2s hP2d (by omega)).choose
          set u3 := (hrem_ex m3 I3 P3 hP3c hP3s hP3d (by omega)).choose
          have h12 : u1 ≠ u2 := fun e => Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 2)) hu1.1 (e ▸ hu2.1)
          have h13 : u1 ≠ u3 := fun e => Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 3)) hu1.1 (e ▸ hu3.1)
          have h23 : u2 ≠ u3 := fun e => Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 3)) hu2.1 (e ▸ hu3.1)
          refine ⟨⟨u1, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, map_add, map_add,
              (mem_filter.mp hu1.1).2, (mem_filter.mp hu2.1).2, (mem_filter.mp hu3.1).2]
            decide
          · intro t ht; rw [Finset.disjoint_right]; intro z hz hzt
            have hz0 := (h0_sub t ht).1 hzt
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (0 : Fin 4) ≠ 1)) hz0 hu1.1
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (0 : Fin 4) ≠ 2)) hz0 hu2.1
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (0 : Fin 4) ≠ 3)) hz0 hu3.1
          · intro t ht; rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
            rw [Finset.disjoint_right]; intro z hz hzt
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hu1.2 i hzt
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 2)) (hP1s i hzt) hu2.1
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 3)) (hP1s i hzt) hu3.1
          · intro t ht; rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
            rw [Finset.disjoint_right]; intro z hz hzt
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 1)) (hP2s i hzt) hu1.1
            · exact hu2.2 i hzt
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 3)) (hP2s i hzt) hu3.1
          · intro t ht; rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
            rw [Finset.disjoint_right]; intro z hz hzt
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 1)) (hP3s i hzt) hu1.1
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 2)) (hP3s i hzt) hu2.1
            · exact hu3.2 i hzt
        · simp only [Lt, dif_neg hodd, List.not_mem_nil] at hs
      have hpw_map : ∀ {k : ℕ} (f : Fin k → Finset (Fin 9)),
          (∀ i j, i ≠ j → Disjoint (f i) (f j)) → ((List.finRange k).map f).Pairwise Disjoint := by
        intro k f hf
        rw [List.pairwise_map]
        exact (List.nodup_finRange k).imp fun {i j} hij => hf i j hij
      have hpw0 : L0.Pairwise Disjoint := hpw_map B0 fun i j hij =>
        Finset.disjoint_singleton.mpr fun e => hij (e0.injective (Subtype.ext e))
      have hpw1 : L1.Pairwise Disjoint := hpw_map P1 hP1d
      have hpw2 : L2.Pairwise Disjoint := hpw_map P2 hP2d
      have hpw3 : L3.Pairwise Disjoint := hpw_map P3 hP3d
      have hpwt : Lt.Pairwise Disjoint := by
        by_cases hodd : I1.card % 2 = 1 ∧ I2.card % 2 = 1 ∧ I3.card % 2 = 1
        · simp [Lt, hodd]
        · simp [Lt, hodd]
      refine ⟨?_, ?_⟩
      · intro s hs
        simp only [L, List.mem_append] at hs
        rcases hs with (((hs | hs) | hs) | hs) | hs
        · exact ⟨(h0_sub s hs).2.1, (h0_sub s hs).2.2⟩
        · exact ⟨(h1_sub s hs).2.1, (h1_sub s hs).2.2⟩
        · exact ⟨(h2_sub s hs).2.1, (h2_sub s hs).2.2⟩
        · exact ⟨(h3_sub s hs).2.1, (h3_sub s hs).2.2⟩
        · exact ⟨(ht_prop s hs).1, (ht_prop s hs).2.1⟩
      · simp only [L, List.pairwise_append]
        refine ⟨⟨⟨⟨hpw0, hpw1, fun s hs t ht => Disjoint.mono (h0_sub s hs).1 (h1_sub t ht).1
            (hdisj_I (by decide : (0 : Fin 4) ≠ 1))⟩,
          hpw2, fun s hs t ht => by
            rcases List.mem_append.mp hs with hs | hs
            · exact Disjoint.mono (h0_sub s hs).1 (h2_sub t ht).1 (hdisj_I (by decide : (0 : Fin 4) ≠ 2))
            · exact Disjoint.mono (h1_sub s hs).1 (h2_sub t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 2))⟩,
          hpw3, fun s hs t ht => by
            simp only [List.mem_append] at hs
            rcases hs with (hs | hs) | hs
            · exact Disjoint.mono (h0_sub s hs).1 (h3_sub t ht).1 (hdisj_I (by decide : (0 : Fin 4) ≠ 3))
            · exact Disjoint.mono (h1_sub s hs).1 (h3_sub t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 3))
            · exact Disjoint.mono (h2_sub s hs).1 (h3_sub t ht).1 (hdisj_I (by decide : (2 : Fin 4) ≠ 3))⟩,
          hpwt, fun s hs t ht => by
            simp only [List.mem_append] at hs
            rcases hs with ((hs | hs) | hs) | hs
            · exact (ht_prop t ht).2.2.1 s hs
            · exact (ht_prop t ht).2.2.2.1 s hs
            · exact (ht_prop t ht).2.2.2.2.1 s hs
            · exact (ht_prop t ht).2.2.2.2.2 s hs⟩
    apply hno5 B5
    · intro i; exact (hL_props.1 _ (List.getElem_mem _)).1
    · intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hL_props.2 i.val j.val _ _ hlt
      · exact (List.pairwise_iff_getElem.mp hL_props.2 j.val i.val _ _ hgt).symm
    · intro i; exact (hL_props.1 _ (List.getElem_mem _)).2
  -- From hpart9 and hblocks_le4, ONLY 3 parity configurations exist!
  have hcases : (I0.card = 1 ∧ (I1.card % 2 + I2.card % 2 + I3.card % 2 = 2)) ∨
      (I0.card = 0 ∧ I1.card % 2 + I2.card % 2 + I3.card % 2 = 1) ∨
      (I0.card = 0 ∧ I1.card % 2 = 1 ∧ I2.card % 2 = 1 ∧ I3.card % 2 = 1) := by
    simp only [m0, m1, m2, m3, mt] at hblocks_le4
    split_ifs at hblocks_le4 <;> omega
  -- Helper to extract an element from S \ biUnion P
  have hex_left : ∀ {m : ℕ} (S : Finset (Fin 9)) (P : Fin m → Finset (Fin 9)),
      (∀ i, (P i).card = 2) → (∀ i, P i ⊆ S) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      2 * m < S.card → ∃ u ∈ S, ∀ i, u ∉ P i := by
    intro m S P hPc hPs hPd hlt
    let U := Finset.univ.biUnion P
    have hUsub : U ⊆ S := Finset.biUnion_subset.mpr fun i _ => hPs i
    have hUcard : U.card = 2 * m := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hPd i j hij)]; simp [hPc, mul_comm]
    rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hUsub, hUcard]; omega : 0 < (S \ U).card) with ⟨u, hu⟩
    rcases mem_sdiff.mp hu with ⟨huS, huU⟩
    exact ⟨u, huS, fun i hi => huU (Finset.mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)⟩
  -- Symmetric helper for Case 1 (4 disjoint blocks in ker π + 2 leftovers u1, u2 in distinct nonzero cosets)
  have hcase1 : ∀ (B : Fin 4 → Finset (Fin 9)) (u₁ u₂ : Fin 9),
      (∀ i, (B i).Nonempty) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, π (∑ idx ∈ B i, a idx) = 0) →
      (∀ i, u₁ ∉ B i) → (∀ i, u₂ ∉ B i) →
      π (a u₁) ≠ 0 → π (a u₂) ≠ 0 → π (a u₁) ≠ π (a u₂) →
      29 ≤ (subseqSums a).card := by
    intro B u₁ u₂ hBne hBdisj hBker hu1 hu2 hπ1 hπ2 hπ12
    obtain ⟨hcov1, hcov0⟩ := h4_cover B hBne hBdisj hBker
    let U := Finset.univ.biUnion B
    have hu12 : u₁ ≠ u₂ := fun e => hπ12 (e ▸ rfl)
    have hc0 := hcoset0_ge8 U hcov1
    have hdu1 : Disjoint {u₁} U := by simp [U, hu1]
    have hdu2 : Disjoint {u₂} U := by simp [U, hu2]
    have hdu12 : Disjoint {u₁, u₂} U := by
      rw [Finset.disjoint_left]; intro z hz hzU
      simp only [mem_insert, mem_singleton] at hz
      rcases Finset.mem_biUnion.mp hzU with ⟨i, _, hi⟩
      rcases hz with rfl | rfl
      · exact hu1 i hi
      · exact hu2 i hi
    have hq1 := hshift_coset U (a u₁) (π (a u₁)) hcov0 ⟨{u₁}, hdu1, ⟨u₁, by simp⟩, by simp⟩ rfl
    have hq2 := hshift_coset U (a u₂) (π (a u₂)) hcov0 ⟨{u₂}, hdu2, ⟨u₂, by simp⟩, by simp⟩ rfl
    have hq3 := hshift_coset U (a u₁ + a u₂) (π (a u₁ + a u₂)) hcov0
      ⟨{u₁, u₂}, hdu12, ⟨u₁, by simp⟩, Finset.sum_pair hu12⟩ rfl
    have hall9 : ∀ q : ZMod 2 × ZMod 2, q ≠ 0 → 9 ≤ ((subseqSums a).filter fun x => π x = q).card := by
      intro q hq
      have htri : q = π (a u₁) ∨ q = π (a u₂) ∨ q = π (a u₁ + a u₂) := by
        rw [map_add]; exact zmod2_pair_span (π (a u₁)) (π (a u₂)) q hπ1 hπ2 hπ12 hq
      rcases htri with h | h | h
      · rw [h]; exact hq1
      · rw [h]; exact hq2
      · rw [h]; exact hq3
    have h1 := hall9 (1, 0) (by decide)
    have h2 := hall9 (0, 1) (by decide)
    have h3 := hall9 (1, 1) (by decide)
    omega
  -- Symmetric helper for Case 2 (4 disjoint pairs in ker π + 1 leftover u in coset q1,
  -- and at least one pair B 0 lies in coset q2 != q1, q2 != 0)
  have hcase2 : ∀ (B : Fin 4 → Finset (Fin 9)) (u x : Fin 9),
      (∀ i, (B i).Nonempty) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, π (∑ idx ∈ B i, a idx) = 0) →
      (∀ i, u ∉ B i) → x ∈ B 0 →
      π (a u) ≠ 0 → π (a x) ≠ 0 → π (a u) ≠ π (a x) →
      29 ≤ (subseqSums a).card := by
    intro B u x hBne hBdisj hBker hu hxB0 hπu hπx hπux
    obtain ⟨hcov1, hcov0⟩ := h4_cover B hBne hBdisj hBker
    let U := Finset.univ.biUnion B
    have hc0 := hcoset0_ge8 U hcov1
    have hdu : Disjoint {u} U := by simp [U, hu]
    have hqu := hshift_coset U (a u) (π (a u)) hcov0 ⟨{u}, hdu, ⟨u, by simp⟩, by simp⟩ rfl
    -- Use the 3 other blocks B 1, B 2, B 3 to get >= 6 sums in ker π, shifted by x and x + u!
    let B3 : Fin 3 → Finset (Fin 9) := fun i => B i.succ
    obtain ⟨b, hb, h0b⟩ := hblocks_zf B3 (fun i => hBne i.succ)
      (fun i j hij => hBdisj _ _ (fun e => hij (Fin.succ_injective _ e))) (fun i => hBker i.succ)
    have hzf_elems : b 0 ≠ 0 ∧ b 1 ≠ 0 ∧ b 2 ≠ 0 ∧
        b 0 + b 1 ≠ 0 ∧ b 0 + b 2 ≠ 0 ∧ b 1 + b 2 ≠ 0 ∧ b 0 + b 1 + b 2 ≠ 0 := by
      have hm : ∀ (I : Finset (Fin 3)), I.Nonempty → ∑ i ∈ I, b i ≠ 0 := fun I hI h =>
        h0b ((mem_subseqSums_iff b 0).mpr ⟨I, hI, h⟩)
      refine ⟨by simpa using hm {0} ⟨0, by simp⟩, by simpa using hm {1} ⟨1, by simp⟩,
        by simpa using hm {2} ⟨2, by simp⟩,
        by simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using hm {0, 1} ⟨0, by simp⟩,
        by simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using hm {0, 2} ⟨0, by simp⟩,
        by simpa [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hm {1, 2} ⟨1, by simp⟩, ?_⟩
      have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), b i = b 0 + b 1 + b 2 := by
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; abel
      exact hsum ▸ hm {0, 1, 2} ⟨0, by simp⟩
    have hS6 := (zmod3_sq_triple_props (b 0) (b 1) (b 2) hzf_elems.1 hzf_elems.2.1 hzf_elems.2.2.1
      hzf_elems.2.2.2.1 hzf_elems.2.2.2.2.1 hzf_elems.2.2.2.2.2.1 hzf_elems.2.2.2.2.2.2).1
    let S : Finset (ZMod 3 × ZMod 3) := {0, b 0} + {0, b 1} + {0, b 2}
    have hS_rep : ∀ s ∈ S, ∃ I : Finset (Fin 3), ∑ i ∈ I, b i = s := by
      intro s hs
      rcases Finset.mem_add.mp hs with ⟨s12, hs12, s3, hs3, rfl⟩
      rcases Finset.mem_add.mp hs12 with ⟨s1, hs1, s2, hs2, rfl⟩
      simp only [mem_insert, mem_singleton] at hs1 hs2 hs3
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
      · exact ⟨∅, by simp⟩
      · exact ⟨{2}, by simp⟩
      · exact ⟨{1}, by simp⟩
      · exact ⟨{1, 2}, by rw [Finset.sum_pair (by decide)]; abel⟩
      · exact ⟨{0}, by simp⟩
      · exact ⟨{0, 2}, by rw [Finset.sum_pair (by decide)]; abel⟩
      · exact ⟨{0, 1}, by rw [Finset.sum_pair (by decide)]; abel⟩
      · exact ⟨{0, 1, 2}, by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; abel⟩
    have hU3_shift : ∀ (W : Finset (Fin 9)) (w : ZMod 6 × ZMod 6) (q : ZMod 2 × ZMod 2),
        (∀ i : Fin 3, Disjoint W (B3 i)) → W.Nonempty → ∑ idx ∈ W, a idx = w → π w = q →
        6 ≤ ((subseqSums a).filter fun z => π z = q).card := by
      intro W w q hWd hWne hWsum hπw
      have hsub : S.image (fun s => w + mulTwoEmb s) ⊆ (subseqSums a).filter fun z => π z = q := by
        intro z hz; rcases mem_image.mp hz with ⟨s, hs, rfl⟩
        obtain ⟨I, rfl⟩ := hS_rep s hs
        have hdisjB : (I : Set (Fin 3)).PairwiseDisjoint B3 := fun i _ j _ hij =>
          hBdisj _ _ (fun e => hij (Fin.succ_injective _ e))
        have hdisjW : Disjoint W (I.biUnion B3) := by
          rw [Finset.disjoint_left]; intro y hyW hyU
          rcases Finset.mem_biUnion.mp hyU with ⟨i, _, hyi⟩
          exact Finset.disjoint_left.mp (hWd i) hyW hyi
        have hker_sum : π (mulTwoEmb (∑ i ∈ I, b i)) = 0 := (mulTwoEmb_iff_ker _).mpr ⟨_, rfl⟩
        refine mem_filter.mpr ⟨(mem_subseqSums_iff a _).mpr
          ⟨W ∪ I.biUnion B3, hWne.mono Finset.subset_union_left, ?_⟩, ?_⟩
        · rw [Finset.sum_union hdisjW, hWsum, Finset.sum_biUnion hdisjB, map_sum mulTwoEmb]
          exact congrArg (w + ·) (Finset.sum_congr rfl fun i _ => (hb i).symm)
        · exact calc toZMod2Pair (w + mulTwoEmb (∑ i ∈ I, b i))
              = toZMod2Pair w + toZMod2Pair (mulTwoEmb (∑ i ∈ I, b i)) := map_add toZMod2Pair _ _
            _ = q + 0 := by
                rw [show toZMod2Pair w = q from hπw, show toZMod2Pair (mulTwoEmb (∑ i ∈ I, b i)) = 0 from hker_sum]
            _ = q := add_zero q
      have hinj : Function.Injective (fun s => w + mulTwoEmb s) :=
        fun s₁ s₂ h => mulTwoEmb_inj (add_left_cancel h)
      calc 6 ≤ S.card := hS6
        _ = (S.image (fun s => w + mulTwoEmb s)).card := (Finset.card_image_of_injective S hinj).symm
        _ ≤ ((subseqSums a).filter fun z => π z = q).card := Finset.card_le_card hsub
    have hux : u ≠ x := fun e => hu 0 (e ▸ hxB0)
    have hqx := hU3_shift {x} (a x) (π (a x)) (fun i => by
      rw [Finset.disjoint_singleton_left]; exact fun hx' => Finset.disjoint_left.mp (hBdisj 0 i.succ (Fin.succ_ne_zero i).symm) hxB0 hx')
      ⟨x, by simp⟩ (by simp) rfl
    have hqux := hU3_shift {u, x} (a u + a x) (π (a u + a x)) (fun i => by
      rw [Finset.disjoint_left]; intro z hz hzBi
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu i.succ hzBi
      · exact Finset.disjoint_left.mp (hBdisj 0 i.succ (Fin.succ_ne_zero i).symm) hxB0 hzBi)
      ⟨u, by simp⟩ (Finset.sum_pair hux) rfl
    -- Now the 4 cosets are 0, π(a u), π(a x), π(a u + a x), with counts >= 8, 9, 6, 6!
    rw [hcoset_sum]
    rw [map_add] at hqux
    exact zmod2_four_sum (fun q => ((subseqSums a).filter fun z => π z = q).card)
      (π (a u)) (π (a x)) hπu hπx hπux hc0 hqu hqx hqux
  -- Now dispatch the 3 cases of hcases!
  rcases hcases with ⟨hI0, hodd2⟩ | ⟨hI0, hodd1⟩ | ⟨hI0, h1odd, h2odd, h3odd⟩
  · -- Case 1: I0.card = 1, two of I1, I2, I3 are odd
    obtain ⟨P1, hP1c, hP1s, hP1d⟩ := exists_disjoint_pairs m1 I1 (by omega)
    obtain ⟨P2, hP2c, hP2s, hP2d⟩ := exists_disjoint_pairs m2 I2 (by omega)
    obtain ⟨P3, hP3c, hP3s, hP3d⟩ := exists_disjoint_pairs m3 I3 (by omega)
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI0
    have hm123 : m1 + m2 + m3 = 3 := by simp only [m1, m2, m3]; omega
    -- Assemble the 4 blocks: {i0} + the 3 pairs from P1, P2, P3
    let L : List (Finset (Fin 9)) := [{i0}] ++ (List.finRange m1).map P1 ++
      (List.finRange m2).map P2 ++ (List.finRange m3).map P3
    have hLlen : L.length = 4 := by simp [L]; omega
    let B4 : Fin 4 → Finset (Fin 9) := fun i => L[i.val]'(hLlen.symm ▸ i.isLt)
    have hB4_ok : (∀ i, (B4 i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (B4 i) (B4 j)) ∧
        (∀ i, π (∑ idx ∈ B4 i, a idx) = 0) := by
      have h0p : ({i0} : Finset (Fin 9)) ⊆ I0 ∧ ({i0} : Finset (Fin 9)).Nonempty ∧ π (∑ idx ∈ ({i0} : Finset (Fin 9)), a idx) = 0 := by
        refine ⟨by rw [hi0], ⟨i0, by simp⟩, ?_⟩
        have : i0 ∈ I0 := hi0 ▸ by simp
        simp [(mem_filter.mp this).2]
      have hpw_map : ∀ {k : ℕ} (f : Fin k → Finset (Fin 9)),
          (∀ i j, i ≠ j → Disjoint (f i) (f j)) → ((List.finRange k).map f).Pairwise Disjoint := fun f hf => by
        rw [List.pairwise_map]; exact (List.nodup_finRange _).imp fun {i j} hij => hf i j hij
      have h1s : ∀ s ∈ (List.finRange m1).map P1, s ⊆ I1 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
        intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        exact ⟨hP1s i, Finset.card_pos.mp (by rw [hP1c i]; omega), hpair_ker (1, 0) _ (hP1c i) (fun idx h => (mem_filter.mp (hP1s i h)).2)⟩
      have h2s : ∀ s ∈ (List.finRange m2).map P2, s ⊆ I2 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
        intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        exact ⟨hP2s i, Finset.card_pos.mp (by rw [hP2c i]; omega), hpair_ker (0, 1) _ (hP2c i) (fun idx h => (mem_filter.mp (hP2s i h)).2)⟩
      have h3s : ∀ s ∈ (List.finRange m3).map P3, s ⊆ I3 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
        intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
        exact ⟨hP3s i, Finset.card_pos.mp (by rw [hP3c i]; omega), hpair_ker (1, 1) _ (hP3c i) (fun idx h => (mem_filter.mp (hP3s i h)).2)⟩
      have hpw : L.Pairwise Disjoint := by
        simp only [L, List.pairwise_append]
        refine ⟨⟨⟨by simp, hpw_map P1 hP1d, fun s hs t ht => by
            simp only [List.mem_singleton] at hs; subst hs
            exact Disjoint.mono h0p.1 (h1s t ht).1 (hdisj_I (by decide : (0 : Fin 4) ≠ 1))⟩,
          hpw_map P2 hP2d, fun s hs t ht => by
            rcases List.mem_append.mp hs with hs | hs
            · simp only [List.mem_singleton] at hs; subst hs
              exact Disjoint.mono h0p.1 (h2s t ht).1 (hdisj_I (by decide : (0 : Fin 4) ≠ 2))
            · exact Disjoint.mono (h1s s hs).1 (h2s t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 2))⟩,
          hpw_map P3 hP3d, fun s hs t ht => by
            simp only [List.mem_append] at hs
            rcases hs with (hs | hs) | hs
            · simp only [List.mem_singleton] at hs; subst hs
              exact Disjoint.mono h0p.1 (h3s t ht).1 (hdisj_I (by decide : (0 : Fin 4) ≠ 3))
            · exact Disjoint.mono (h1s s hs).1 (h3s t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 3))
            · exact Disjoint.mono (h2s s hs).1 (h3s t ht).1 (hdisj_I (by decide : (2 : Fin 4) ≠ 3))⟩
      have hmem : ∀ s ∈ L, s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
        intro s hs; simp only [L, List.mem_append, List.mem_singleton] at hs
        rcases hs with ((rfl | hs) | hs) | hs
        · exact ⟨h0p.2.1, h0p.2.2⟩
        · exact ⟨(h1s s hs).2.1, (h1s s hs).2.2⟩
        · exact ⟨(h2s s hs).2.1, (h2s s hs).2.2⟩
        · exact ⟨(h3s s hs).2.1, (h3s s hs).2.2⟩
      refine ⟨fun i => (hmem _ (List.getElem_mem _)).1, fun i j hij => ?_, fun i => (hmem _ (List.getElem_mem _)).2⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw i.val j.val _ _ hlt
      · exact (List.pairwise_iff_getElem.mp hpw j.val i.val _ _ hgt).symm
    have hnot_B4_1 : ∀ u ∈ I1, (∀ i, u ∉ P1 i) → ∀ i, u ∉ B4 i := by
      intro u hu hnu i hmem
      have hs : B4 i ∈ L := List.getElem_mem _
      simp only [L, List.mem_append, List.mem_singleton] at hs
      rcases hs with ((heq | hs) | hs) | hs
      · rw [heq, Finset.mem_singleton] at hmem
        exact Finset.disjoint_left.mp (hdisj_I (by decide : (0 : Fin 4) ≠ 1)) (hi0 ▸ (by simp [hmem])) hu
      · rcases List.mem_map.mp hs with ⟨j, _, hj⟩; exact hnu j (hj ▸ hmem)
      · rcases List.mem_map.mp hs with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 2)) hu (hP2s j (hj ▸ hmem))
      · rcases List.mem_map.mp hs with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 3)) hu (hP3s j (hj ▸ hmem))
    have hnot_B4_2 : ∀ u ∈ I2, (∀ i, u ∉ P2 i) → ∀ i, u ∉ B4 i := by
      intro u hu hnu i hmem
      have hs : B4 i ∈ L := List.getElem_mem _
      simp only [L, List.mem_append, List.mem_singleton] at hs
      rcases hs with ((heq | hs) | hs) | hs
      · rw [heq, Finset.mem_singleton] at hmem
        exact Finset.disjoint_left.mp (hdisj_I (by decide : (0 : Fin 4) ≠ 2)) (hi0 ▸ (by simp [hmem])) hu
      · rcases List.mem_map.mp hs with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 1)) hu (hP1s j (hj ▸ hmem))
      · rcases List.mem_map.mp hs with ⟨j, _, hj⟩; exact hnu j (hj ▸ hmem)
      · rcases List.mem_map.mp hs with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 3)) hu (hP3s j (hj ▸ hmem))
    have hnot_B4_3 : ∀ u ∈ I3, (∀ i, u ∉ P3 i) → ∀ i, u ∉ B4 i := by
      intro u hu hnu i hmem
      have hs : B4 i ∈ L := List.getElem_mem _
      simp only [L, List.mem_append, List.mem_singleton] at hs
      rcases hs with ((heq | hs) | hs) | hs
      · rw [heq, Finset.mem_singleton] at hmem
        exact Finset.disjoint_left.mp (hdisj_I (by decide : (0 : Fin 4) ≠ 3)) (hi0 ▸ (by simp [hmem])) hu
      · rcases List.mem_map.mp hs with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 1)) hu (hP1s j (hj ▸ hmem))
      · rcases List.mem_map.mp hs with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 2)) hu (hP2s j (hj ▸ hmem))
      · rcases List.mem_map.mp hs with ⟨j, _, hj⟩; exact hnu j (hj ▸ hmem)
    by_cases h12 : I1.card % 2 = 1 ∧ I2.card % 2 = 1
    · obtain ⟨u1, hu1, hnu1⟩ := hex_left I1 P1 hP1c hP1s hP1d (by omega)
      obtain ⟨u2, hu2, hnu2⟩ := hex_left I2 P2 hP2c hP2s hP2d (by omega)
      exact hcase1 B4 u1 u2 hB4_ok.1 hB4_ok.2.1 hB4_ok.2.2 (hnot_B4_1 u1 hu1 hnu1) (hnot_B4_2 u2 hu2 hnu2)
        (by rw [(mem_filter.mp hu1).2]; decide) (by rw [(mem_filter.mp hu2).2]; decide)
        (by rw [(mem_filter.mp hu1).2, (mem_filter.mp hu2).2]; decide)
    · by_cases h13 : I1.card % 2 = 1 ∧ I3.card % 2 = 1
      · obtain ⟨u1, hu1, hnu1⟩ := hex_left I1 P1 hP1c hP1s hP1d (by omega)
        obtain ⟨u3, hu3, hnu3⟩ := hex_left I3 P3 hP3c hP3s hP3d (by omega)
        exact hcase1 B4 u1 u3 hB4_ok.1 hB4_ok.2.1 hB4_ok.2.2 (hnot_B4_1 u1 hu1 hnu1) (hnot_B4_3 u3 hu3 hnu3)
          (by rw [(mem_filter.mp hu1).2]; decide) (by rw [(mem_filter.mp hu3).2]; decide)
          (by rw [(mem_filter.mp hu1).2, (mem_filter.mp hu3).2]; decide)
      · have h23 : I2.card % 2 = 1 ∧ I3.card % 2 = 1 := by omega
        obtain ⟨u2, hu2, hnu2⟩ := hex_left I2 P2 hP2c hP2s hP2d (by omega)
        obtain ⟨u3, hu3, hnu3⟩ := hex_left I3 P3 hP3c hP3s hP3d (by omega)
        exact hcase1 B4 u2 u3 hB4_ok.1 hB4_ok.2.1 hB4_ok.2.2 (hnot_B4_2 u2 hu2 hnu2) (hnot_B4_3 u3 hu3 hnu3)
          (by rw [(mem_filter.mp hu2).2]; decide) (by rw [(mem_filter.mp hu3).2]; decide)
          (by rw [(mem_filter.mp hu2).2, (mem_filter.mp hu3).2]; decide)
  · -- Case 2: I0.card = 0, exactly one of I1, I2, I3 is odd (so 4 pairs + 1 leftover u)
    -- Note: not all 9 elements can lie in one coset q (else a lies in index-2 subgroup of order 18, D = 8 < 9!)
    have hno_single_coset : ∀ q : ZMod 2 × ZMod 2, (Finset.univ.filter fun i : Fin 9 => π (a i) = q).card < 9 := by
      intro q
      by_contra hge
      have hall : ∀ i : Fin 9, π (a i) = q := fun i => by
        have hle9 : (Finset.univ.filter fun i : Fin 9 => π (a i) = q).card ≤ 9 :=
          (Finset.card_le_univ _).trans (by decide)
        have huniv : Finset.univ.filter (fun i : Fin 9 => π (a i) = q) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
        have hmem : i ∈ Finset.univ.filter (fun i : Fin 9 => π (a i) = q) := by rw [huniv]; exact mem_univ i
        exact (mem_filter.mp hmem).2
      let L : AddSubgroup (ZMod 6 × ZMod 6) := (AddSubgroup.zmultiples q).comap π
      have haL : ∀ i : Fin 9, a i ∈ L := fun i => by
        change π (a i) ∈ AddSubgroup.zmultiples q
        rw [hall i]; exact AddSubgroup.mem_zmultiples q
      let aL : Fin 9 → L := fun i => ⟨a i, haL i⟩
      have h0L : 0 ∉ subseqSums aL := by
        intro hm; apply h0
        rw [← subseqSums_restrict L a haL]; exact mem_image.mpr ⟨0, hm, rfl⟩
      have hG6 : HasRankLeTwo (ZMod 6 × ZMod 6) := hasRankLeTwo_zmod_prod 6
      have hL_rk := hasRankLeTwo_subgroup hG6 L
      have hdav := davenport_rankLeTwo hL_rk aL h0L
      obtain ⟨hd, he, _, hcardL, _⟩ := rankLeTwo_params hL_rk
      have hexp_le6 : AddMonoid.exponent L ≤ 6 := by
        have hdvd : AddMonoid.exponent L ∣ 6 := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
          apply Subtype.ext; change 6 • x.1 = 0; rcases x.1 with ⟨u, v⟩; revert u v; decide
        exact Nat.le_of_dvd (by omega) hdvd
      -- |L| <= 18 because |zmultiples q| <= 2 and |ker π| = 9!
      have hL_card_le18 : Fintype.card L ≤ 18 := by
        have hsub : (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => x ∈ L).card ≤ 18 := by
          calc (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => x ∈ L).card
              ≤ (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = 0 ∨ π x = q).card := by
                apply Finset.card_le_card; intro x hx
                have hxL : π x ∈ AddSubgroup.zmultiples q := (mem_filter.mp hx).2
                refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                rcases hxL with ⟨z, hz⟩
                dsimp only at hz
                have : z • q = 0 ∨ z • q = q := by
                  have h2q : (2 : ℤ) • q = 0 := zmod2_two_zsmul q
                  have hmod := Int.mul_ediv_add_emod z 2
                  have heq : z • q = (z % 2) • q := by
                    calc z • q = (2 * (z / 2) + z % 2) • q := by rw [hmod]
                      _ = (2 * (z / 2)) • q + (z % 2) • q := add_zsmul _ _ _
                      _ = (z / 2) • ((2 : ℤ) • q) + (z % 2) • q := by rw [mul_comm, mul_zsmul]
                      _ = (z % 2) • q := by rw [h2q, smul_zero, zero_add]
                  rw [heq]
                  have : z % 2 = 0 ∨ z % 2 = 1 := by omega
                  rcases this with h | h <;> simp [h]
                rwa [← hz]
            _ ≤ (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = 0).card +
                (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = q).card := by
                have hsubu : (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = 0 ∨ π x = q) ⊆
                    (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = 0) ∪
                    (Finset.univ.filter fun x : ZMod 6 × ZMod 6 => π x = q) := by
                  intro x hx; simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢; exact hx
                exact (Finset.card_le_card hsubu).trans (Finset.card_union_le _ _)
            _ = 18 := by rw [zmod2_ker_card9 0, zmod2_ker_card9 q]
        rwa [← Fintype.card_subtype] at hsub
      -- Wait: if he <= 3, then hd + he - 2 <= 3 + 3 - 2 = 4 < 9; if he = 6, hd <= 18 / 6 = 3, hd + he - 2 <= 7 < 9!
      have : coExp L ≤ 3 ∨ AddMonoid.exponent L ≤ 5 := by
        by_cases he6 : AddMonoid.exponent L = 6
        · left; rw [he6] at hcardL; omega
        · right; omega
      rcases this with hco3 | he5
      · omega
      · -- Note coExp L | exp L <= 5, so coExp L <= exp L <= 5, and if coExp L = 5 then |L| >= 25 > 18!
        have hle : coExp L ≤ AddMonoid.exponent L := Nat.le_of_dvd (by omega) (rankLeTwo_params hL_rk).2.2.1
        nlinarith
    have hI1lt : I1.card < 9 := hno_single_coset (1, 0)
    have hI2lt : I2.card < 9 := hno_single_coset (0, 1)
    have hI3lt : I3.card < 9 := hno_single_coset (1, 1)
    obtain ⟨P1, hP1c, hP1s, hP1d⟩ := exists_disjoint_pairs m1 I1 (by omega)
    obtain ⟨P2, hP2c, hP2s, hP2d⟩ := exists_disjoint_pairs m2 I2 (by omega)
    obtain ⟨P3, hP3c, hP3s, hP3d⟩ := exists_disjoint_pairs m3 I3 (by omega)
    have hm123 : m1 + m2 + m3 = 4 := by simp only [m1, m2, m3]; omega
    -- Assemble any ordering of P1, P2, P3 as B4 putting a pair from a chosen nonzero m_j first!
    have hbuild : ∀ (L : List (Finset (Fin 9))) (u : Fin 9) (hLen : L.length = 4),
        L.Pairwise Disjoint →
        (∀ s ∈ L, s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0) →
        (∀ s ∈ L, u ∉ s) →
        ∀ x ∈ L[0]'(by omega), π (a u) ≠ 0 → π (a x) ≠ 0 → π (a u) ≠ π (a x) →
        29 ≤ (subseqSums a).card := by
      intro L u hLen hpw hmem hnu x hx0 hπu hπx hπux
      let B4 : Fin 4 → Finset (Fin 9) := fun i => L[i.val]'(hLen.symm ▸ i.isLt)
      exact hcase2 B4 u x
        (fun i => (hmem _ (List.getElem_mem _)).1)
        (fun i j hij => by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hpw i.val j.val _ _ hlt
          · exact (List.pairwise_iff_getElem.mp hpw j.val i.val _ _ hgt).symm)
        (fun i => (hmem _ (List.getElem_mem _)).2)
        (fun i => hnu _ (List.getElem_mem _))
        hx0 hπu hπx hπux
    have hpw_map : ∀ {k : ℕ} (f : Fin k → Finset (Fin 9)),
        (∀ i j, i ≠ j → Disjoint (f i) (f j)) → ((List.finRange k).map f).Pairwise Disjoint := fun f hf => by
      rw [List.pairwise_map]; exact (List.nodup_finRange _).imp fun {i j} hij => hf i j hij
    have h1s : ∀ s ∈ (List.finRange m1).map P1, s ⊆ I1 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      exact ⟨hP1s i, Finset.card_pos.mp (by rw [hP1c i]; omega), hpair_ker (1, 0) _ (hP1c i) (fun idx h => (mem_filter.mp (hP1s i h)).2)⟩
    have h2s : ∀ s ∈ (List.finRange m2).map P2, s ⊆ I2 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      exact ⟨hP2s i, Finset.card_pos.mp (by rw [hP2c i]; omega), hpair_ker (0, 1) _ (hP2c i) (fun idx h => (mem_filter.mp (hP2s i h)).2)⟩
    have h3s : ∀ s ∈ (List.finRange m3).map P3, s ⊆ I3 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      exact ⟨hP3s i, Finset.card_pos.mp (by rw [hP3c i]; omega), hpair_ker (1, 1) _ (hP3c i) (fun idx h => (mem_filter.mp (hP3s i h)).2)⟩
    let L1 := (List.finRange m1).map P1
    let L2 := (List.finRange m2).map P2
    let L3 := (List.finRange m3).map P3
    have hpw123 : (L1 ++ L2 ++ L3).Pairwise Disjoint := by
      simp only [List.pairwise_append]
      exact ⟨⟨hpw_map P1 hP1d, hpw_map P2 hP2d, fun s hs t ht =>
        Disjoint.mono (h1s s hs).1 (h2s t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 2))⟩,
        hpw_map P3 hP3d, fun s hs t ht => by
          rcases List.mem_append.mp hs with hs | hs
          · exact Disjoint.mono (h1s s hs).1 (h3s t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 3))
          · exact Disjoint.mono (h2s s hs).1 (h3s t ht).1 (hdisj_I (by decide : (2 : Fin 4) ≠ 3))⟩
    have hpw213 : (L2 ++ L1 ++ L3).Pairwise Disjoint := by
      simp only [List.pairwise_append]
      exact ⟨⟨hpw_map P2 hP2d, hpw_map P1 hP1d, fun s hs t ht =>
        Disjoint.mono (h2s s hs).1 (h1s t ht).1 (hdisj_I (by decide : (2 : Fin 4) ≠ 1))⟩,
        hpw_map P3 hP3d, fun s hs t ht => by
          rcases List.mem_append.mp hs with hs | hs
          · exact Disjoint.mono (h2s s hs).1 (h3s t ht).1 (hdisj_I (by decide : (2 : Fin 4) ≠ 3))
          · exact Disjoint.mono (h1s s hs).1 (h3s t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 3))⟩
    have hpw312 : (L3 ++ L1 ++ L2).Pairwise Disjoint := by
      simp only [List.pairwise_append]
      exact ⟨⟨hpw_map P3 hP3d, hpw_map P1 hP1d, fun s hs t ht =>
        Disjoint.mono (h3s s hs).1 (h1s t ht).1 (hdisj_I (by decide : (3 : Fin 4) ≠ 1))⟩,
        hpw_map P2 hP2d, fun s hs t ht => by
          rcases List.mem_append.mp hs with hs | hs
          · exact Disjoint.mono (h3s s hs).1 (h2s t ht).1 (hdisj_I (by decide : (3 : Fin 4) ≠ 2))
          · exact Disjoint.mono (h1s s hs).1 (h2s t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 2))⟩
    by_cases h1o : I1.card % 2 = 1
    · obtain ⟨u, hu, hnu⟩ := hex_left I1 P1 hP1c hP1s hP1d (by omega)
      have hm23 : 1 ≤ m2 ∨ 1 ≤ m3 := by simp only [m2, m3]; omega
      rcases hm23 with hm2 | hm3
      · have hLlen : (L2 ++ L1 ++ L3).length = 4 := by simp [L1, L2, L3]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hP2c ⟨0, hm2⟩]; omega)
        have h0eq : (L2 ++ L1 ++ L3)[0]'(by omega) = P2 ⟨0, hm2⟩ := by
          have hL2pos : 0 < L2.length := by simp [L2]; omega
          rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left hL2pos]; simp [L2]
        exact hbuild (L2 ++ L1 ++ L3) u hLlen hpw213 (fun s hs => by
          simp only [List.mem_append] at hs
          rcases hs with (hs | hs) | hs
          · exact ⟨(h2s s hs).2.1, (h2s s hs).2.2⟩
          · exact ⟨(h1s s hs).2.1, (h1s s hs).2.2⟩
          · exact ⟨(h3s s hs).2.1, (h3s s hs).2.2⟩)
          (fun s hs h => by
            simp only [List.mem_append] at hs
            rcases hs with (hs | hs) | hs
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 2)) hu ((h2s s hs).1 h)
            · rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hnu j h
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 3)) hu ((h3s s hs).1 h))
          x (h0eq.symm ▸ hx) (by rw [(mem_filter.mp hu).2]; decide)
          (by rw [(mem_filter.mp (hP2s ⟨0, hm2⟩ hx)).2]; decide)
          (by rw [(mem_filter.mp hu).2, (mem_filter.mp (hP2s ⟨0, hm2⟩ hx)).2]; decide)
      · have hLlen : (L3 ++ L1 ++ L2).length = 4 := by simp [L1, L2, L3]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hP3c ⟨0, hm3⟩]; omega)
        have h0eq : (L3 ++ L1 ++ L2)[0]'(by omega) = P3 ⟨0, hm3⟩ := by
          have hL3pos : 0 < L3.length := by simp [L3]; omega
          rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left hL3pos]; simp [L3]
        exact hbuild (L3 ++ L1 ++ L2) u hLlen hpw312 (fun s hs => by
          simp only [List.mem_append] at hs
          rcases hs with (hs | hs) | hs
          · exact ⟨(h3s s hs).2.1, (h3s s hs).2.2⟩
          · exact ⟨(h1s s hs).2.1, (h1s s hs).2.2⟩
          · exact ⟨(h2s s hs).2.1, (h2s s hs).2.2⟩)
          (fun s hs h => by
            simp only [List.mem_append] at hs
            rcases hs with (hs | hs) | hs
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 3)) hu ((h3s s hs).1 h)
            · rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hnu j h
            · exact Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 2)) hu ((h2s s hs).1 h))
          x (h0eq.symm ▸ hx) (by rw [(mem_filter.mp hu).2]; decide)
          (by rw [(mem_filter.mp (hP3s ⟨0, hm3⟩ hx)).2]; decide)
          (by rw [(mem_filter.mp hu).2, (mem_filter.mp (hP3s ⟨0, hm3⟩ hx)).2]; decide)
    · by_cases h2o : I2.card % 2 = 1
      · obtain ⟨u, hu, hnu⟩ := hex_left I2 P2 hP2c hP2s hP2d (by omega)
        have hm13 : 1 ≤ m1 ∨ 1 ≤ m3 := by simp only [m1, m3]; omega
        rcases hm13 with hm1 | hm3
        · have hLlen : (L1 ++ L2 ++ L3).length = 4 := by simp [L1, L2, L3]; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hP1c ⟨0, hm1⟩]; omega)
          have h0eq : (L1 ++ L2 ++ L3)[0]'(by omega) = P1 ⟨0, hm1⟩ := by
            have hL1pos : 0 < L1.length := by simp [L1]; omega
            rw [List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_left hL1pos]; simp [L1]
          exact hbuild (L1 ++ L2 ++ L3) u hLlen hpw123 (fun s hs => by
            simp only [List.mem_append] at hs
            rcases hs with (hs | hs) | hs
            · exact ⟨(h1s s hs).2.1, (h1s s hs).2.2⟩
            · exact ⟨(h2s s hs).2.1, (h2s s hs).2.2⟩
            · exact ⟨(h3s s hs).2.1, (h3s s hs).2.2⟩)
            (fun s hs h => by
              simp only [List.mem_append] at hs
              rcases hs with (hs | hs) | hs
              · exact Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 1)) hu ((h1s s hs).1 h)
              · rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hnu j h
              · exact Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 3)) hu ((h3s s hs).1 h))
            x (h0eq.symm ▸ hx) (by rw [(mem_filter.mp hu).2]; decide)
            (by rw [(mem_filter.mp (hP1s ⟨0, hm1⟩ hx)).2]; decide)
            (by rw [(mem_filter.mp hu).2, (mem_filter.mp (hP1s ⟨0, hm1⟩ hx)).2]; decide)
        · have hLlen : (L3 ++ L1 ++ L2).length = 4 := by simp [L1, L2, L3]; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hP3c ⟨0, hm3⟩]; omega)
          have h0eq : (L3 ++ L1 ++ L2)[0]'(by omega) = P3 ⟨0, hm3⟩ := by
            have hL3pos : 0 < L3.length := by simp [L3]; omega
            rw [List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_left hL3pos]; simp [L3]
          exact hbuild (L3 ++ L1 ++ L2) u hLlen hpw312 (fun s hs => by
            simp only [List.mem_append] at hs
            rcases hs with (hs | hs) | hs
            · exact ⟨(h3s s hs).2.1, (h3s s hs).2.2⟩
            · exact ⟨(h1s s hs).2.1, (h1s s hs).2.2⟩
            · exact ⟨(h2s s hs).2.1, (h2s s hs).2.2⟩)
            (fun s hs h => by
              simp only [List.mem_append] at hs
              rcases hs with (hs | hs) | hs
              · exact Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 3)) hu ((h3s s hs).1 h)
              · exact Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 1)) hu ((h1s s hs).1 h)
              · rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hnu j h)
            x (h0eq.symm ▸ hx) (by rw [(mem_filter.mp hu).2]; decide)
            (by rw [(mem_filter.mp (hP3s ⟨0, hm3⟩ hx)).2]; decide)
            (by rw [(mem_filter.mp hu).2, (mem_filter.mp (hP3s ⟨0, hm3⟩ hx)).2]; decide)
      · have h3o : I3.card % 2 = 1 := by omega
        obtain ⟨u, hu, hnu⟩ := hex_left I3 P3 hP3c hP3s hP3d (by omega)
        have hm12 : 1 ≤ m1 ∨ 1 ≤ m2 := by simp only [m1, m2]; omega
        rcases hm12 with hm1 | hm2
        · have hLlen : (L1 ++ L2 ++ L3).length = 4 := by simp [L1, L2, L3]; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hP1c ⟨0, hm1⟩]; omega)
          have h0eq : (L1 ++ L2 ++ L3)[0]'(by omega) = P1 ⟨0, hm1⟩ := by
            have hL1pos : 0 < L1.length := by simp [L1]; omega
            rw [List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_left hL1pos]; simp [L1]
          exact hbuild (L1 ++ L2 ++ L3) u hLlen hpw123 (fun s hs => by
            simp only [List.mem_append] at hs
            rcases hs with (hs | hs) | hs
            · exact ⟨(h1s s hs).2.1, (h1s s hs).2.2⟩
            · exact ⟨(h2s s hs).2.1, (h2s s hs).2.2⟩
            · exact ⟨(h3s s hs).2.1, (h3s s hs).2.2⟩)
            (fun s hs h => by
              simp only [List.mem_append] at hs
              rcases hs with (hs | hs) | hs
              · exact Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 1)) hu ((h1s s hs).1 h)
              · exact Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 2)) hu ((h2s s hs).1 h)
              · rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hnu j h)
            x (h0eq.symm ▸ hx) (by rw [(mem_filter.mp hu).2]; decide)
            (by rw [(mem_filter.mp (hP1s ⟨0, hm1⟩ hx)).2]; decide)
            (by rw [(mem_filter.mp hu).2, (mem_filter.mp (hP1s ⟨0, hm1⟩ hx)).2]; decide)
        · have hLlen : (L2 ++ L1 ++ L3).length = 4 := by simp [L1, L2, L3]; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hP2c ⟨0, hm2⟩]; omega)
          have h0eq : (L2 ++ L1 ++ L3)[0]'(by omega) = P2 ⟨0, hm2⟩ := by
            have hL2pos : 0 < L2.length := by simp [L2]; omega
            rw [List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_left hL2pos]; simp [L2]
          exact hbuild (L2 ++ L1 ++ L3) u hLlen hpw213 (fun s hs => by
            simp only [List.mem_append] at hs
            rcases hs with (hs | hs) | hs
            · exact ⟨(h2s s hs).2.1, (h2s s hs).2.2⟩
            · exact ⟨(h1s s hs).2.1, (h1s s hs).2.2⟩
            · exact ⟨(h3s s hs).2.1, (h3s s hs).2.2⟩)
            (fun s hs h => by
              simp only [List.mem_append] at hs
              rcases hs with (hs | hs) | hs
              · exact Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 2)) hu ((h2s s hs).1 h)
              · exact Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 1)) hu ((h1s s hs).1 h)
              · rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hnu j h)
            x (h0eq.symm ▸ hx) (by rw [(mem_filter.mp hu).2]; decide)
            (by rw [(mem_filter.mp (hP2s ⟨0, hm2⟩ hx)).2]; decide)
            (by rw [(mem_filter.mp hu).2, (mem_filter.mp (hP2s ⟨0, hm2⟩ hx)).2]; decide)
  · -- Case 3: I0.card = 0, I1, I2, I3 all odd: 3 pairs + 1 triple {u1, u2, u3}!
    obtain ⟨P1, hP1c, hP1s, hP1d⟩ := exists_disjoint_pairs m1 I1 (by omega)
    obtain ⟨P2, hP2c, hP2s, hP2d⟩ := exists_disjoint_pairs m2 I2 (by omega)
    obtain ⟨P3, hP3c, hP3s, hP3d⟩ := exists_disjoint_pairs m3 I3 (by omega)
    obtain ⟨u1, hu1, hnu1⟩ := hex_left I1 P1 hP1c hP1s hP1d (by omega)
    obtain ⟨u2, hu2, hnu2⟩ := hex_left I2 P2 hP2c hP2s hP2d (by omega)
    obtain ⟨u3, hu3, hnu3⟩ := hex_left I3 P3 hP3c hP3s hP3d (by omega)
    have hm123 : m1 + m2 + m3 = 3 := by simp only [m1, m2, m3]; omega
    let L3p : List (Finset (Fin 9)) := (List.finRange m1).map P1 ++
      (List.finRange m2).map P2 ++ (List.finRange m3).map P3
    have hL3len : L3p.length = 3 := by simp [L3p]; omega
    let B3 : Fin 3 → Finset (Fin 9) := fun i => L3p[i.val]'(hL3len.symm ▸ i.isLt)
    have h12 : u1 ≠ u2 := fun e => Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 2)) hu1 (e ▸ hu2)
    have h13 : u1 ≠ u3 := fun e => Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 3)) hu1 (e ▸ hu3)
    have h23 : u2 ≠ u3 := fun e => Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 3)) hu2 (e ▸ hu3)
    have hpw_map : ∀ {k : ℕ} (f : Fin k → Finset (Fin 9)),
        (∀ i j, i ≠ j → Disjoint (f i) (f j)) → ((List.finRange k).map f).Pairwise Disjoint := fun f hf => by
      rw [List.pairwise_map]; exact (List.nodup_finRange _).imp fun {i j} hij => hf i j hij
    have h1s : ∀ s ∈ (List.finRange m1).map P1, s ⊆ I1 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      exact ⟨hP1s i, Finset.card_pos.mp (by rw [hP1c i]; omega), hpair_ker (1, 0) _ (hP1c i) (fun idx h => (mem_filter.mp (hP1s i h)).2)⟩
    have h2s : ∀ s ∈ (List.finRange m2).map P2, s ⊆ I2 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      exact ⟨hP2s i, Finset.card_pos.mp (by rw [hP2c i]; omega), hpair_ker (0, 1) _ (hP2c i) (fun idx h => (mem_filter.mp (hP2s i h)).2)⟩
    have h3s : ∀ s ∈ (List.finRange m3).map P3, s ⊆ I3 ∧ s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 := by
      intro s hs; rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      exact ⟨hP3s i, Finset.card_pos.mp (by rw [hP3c i]; omega), hpair_ker (1, 1) _ (hP3c i) (fun idx h => (mem_filter.mp (hP3s i h)).2)⟩
    have hL3pw : L3p.Pairwise Disjoint := by
      simp only [L3p, List.pairwise_append]
      exact ⟨⟨hpw_map P1 hP1d, hpw_map P2 hP2d, fun s hs t ht =>
        Disjoint.mono (h1s s hs).1 (h2s t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 2))⟩,
        hpw_map P3 hP3d, fun s hs t ht => by
          rcases List.mem_append.mp hs with hs | hs
          · exact Disjoint.mono (h1s s hs).1 (h3s t ht).1 (hdisj_I (by decide : (1 : Fin 4) ≠ 3))
          · exact Disjoint.mono (h2s s hs).1 (h3s t ht).1 (hdisj_I (by decide : (2 : Fin 4) ≠ 3))⟩
    have hL3mem : ∀ s ∈ L3p, s.Nonempty ∧ π (∑ idx ∈ s, a idx) = 0 ∧ u1 ∉ s ∧ u2 ∉ s ∧ u3 ∉ s := by
      intro s hs; simp only [L3p, List.mem_append] at hs
      rcases hs with (hs | hs) | hs
      · refine ⟨(h1s s hs).2.1, (h1s s hs).2.2, ?_, ?_, ?_⟩
        · rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hnu1 j
        · exact fun h => Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 2)) ((h1s s hs).1 h) hu2
        · exact fun h => Finset.disjoint_left.mp (hdisj_I (by decide : (1 : Fin 4) ≠ 3)) ((h1s s hs).1 h) hu3
      · refine ⟨(h2s s hs).2.1, (h2s s hs).2.2, ?_, ?_, ?_⟩
        · exact fun h => Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 1)) ((h2s s hs).1 h) hu1
        · rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hnu2 j
        · exact fun h => Finset.disjoint_left.mp (hdisj_I (by decide : (2 : Fin 4) ≠ 3)) ((h2s s hs).1 h) hu3
      · refine ⟨(h3s s hs).2.1, (h3s s hs).2.2, ?_, ?_, ?_⟩
        · exact fun h => Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 1)) ((h3s s hs).1 h) hu1
        · exact fun h => Finset.disjoint_left.mp (hdisj_I (by decide : (3 : Fin 4) ≠ 2)) ((h3s s hs).1 h) hu2
        · rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hnu3 j
    exact zmod6_sq_len9_case3 a h0 B3 u1 u2 u3
      (fun i => (hL3mem _ (List.getElem_mem _)).1)
      (fun i j hij => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL3pw i.val j.val _ _ hlt
        · exact (List.pairwise_iff_getElem.mp hL3pw j.val i.val _ _ hgt).symm)
      (fun i => (hL3mem _ (List.getElem_mem _)).2.1)
      (fun i => (hL3mem _ (List.getElem_mem _)).2.2.1)
      (fun i => (hL3mem _ (List.getElem_mem _)).2.2.2.1)
      (fun i => (hL3mem _ (List.getElem_mem _)).2.2.2.2)
      (mem_filter.mp hu1).2 (mem_filter.mp hu2).2 (mem_filter.mp hu3).2

/-- Finitary ZMod 6 support lemma: a 4-element support with <= 1 exit under generators must be
a 4-element contiguous interval and every generator has value 1 or 5. -/
private lemma zmod6_supp_trichotomy :
    ∀ supp : Finset (ZMod 6), supp.card = 4 →
      ((∃ r : ZMod 6, supp = {r, r + 1, r + 2, r + 3}) ∧
        (∀ q : ZMod 6, q ≠ 0 → (supp.filter fun g => g + q ∉ supp).card ≤ 1 → q = 1 ∨ q = 5)) ∨
      (∀ q : ZMod 6, q ≠ 0 → (supp.filter fun g => g + q ∉ supp).card ≤ 1 → q = 3) ∨
      (∀ q : ZMod 6, q ≠ 0 → (supp.filter fun g => g + q ∉ supp).card ≤ 1 → q = 2 ∨ q = 4) := by
  decide

/-- 4x4 box diagonal lemma in ZMod 6 x ZMod 6: any subset B' of {0,1,2,3}^2 of size >= 13
has (1,1)-boundary >= 5 and (1,5)-boundary >= 5. -/
private lemma zmod6_box_diagonal (B' : Finset (ZMod 6 × ZMod 6))
    (hsub : ∀ p ∈ B', p.1.val ≤ 3 ∧ p.2.val ≤ 3) (hcard : 13 ≤ B'.card) :
    5 ≤ ((((1 : ZMod 6), (1 : ZMod 6)) +ᵥ B') \ B').card ∧
    5 ≤ ((((1 : ZMod 6), (5 : ZMod 6)) +ᵥ B') \ B').card := by
  let v11 : ZMod 6 × ZMod 6 := (1, 1)
  let v15 : ZMod 6 × ZMod 6 := (1, 5)
  -- 7 diagonals for (1,1): c(u, v) = u.val + 3 - v.val ∈ Fin 7
  let d1 : ZMod 6 × ZMod 6 → ℕ := fun p => p.1.val + 3 - p.2.val
  let S1 : Finset ℕ := B'.image d1
  have hS1_le : S1.card ≤ ((v11 +ᵥ B') \ B').card := by
    have hper : ∀ c ∈ S1, 1 ≤ (((v11 +ᵥ B') \ B').filter fun p => p.1.val + 3 - p.2.val = c).card := by
      intro c hc
      let F := B'.filter fun p => d1 p = c
      have hFne : F.Nonempty := by
        rcases mem_image.mp hc with ⟨p, hp, rfl⟩
        exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
      obtain ⟨p, hpF, hpmax⟩ := Finset.exists_max_image F (fun p => p.1.val) hFne
      have hpB : p ∈ B' := (mem_filter.mp hpF).1
      have hpc : d1 p = c := (mem_filter.mp hpF).2
      have hp1 : p.1.val ≤ 3 := (hsub p hpB).1
      have hp2 : p.2.val ≤ 3 := (hsub p hpB).2
      have hnext_nB : v11 +ᵥ p ∉ B' := by
        intro hm
        have h1v : (v11 +ᵥ p).1.val = p.1.val + 1 := by
          change (1 + p.1).val = p.1.val + 1
          rw [ZMod.val_add]; change (1 + p.1.val) % 6 = p.1.val + 1; omega
        have h2v : (v11 +ᵥ p).2.val = p.2.val + 1 := by
          change (1 + p.2).val = p.2.val + 1
          rw [ZMod.val_add]; change (1 + p.2.val) % 6 = p.2.val + 1; omega
        have hm1 := (hsub _ hm).1; have hm2 := (hsub _ hm).2
        have hlt3 : p.1.val < 3 := by omega
        dsimp only [d1] at hpc
        have hnextF : v11 +ᵥ p ∈ F := mem_filter.mpr ⟨hm, by dsimp only [d1]; omega⟩
        have hle := hpmax _ hnextF
        omega
      have hnext_d : (v11 +ᵥ p).1.val + 3 - (v11 +ᵥ p).2.val = c := by
        have h1v : (v11 +ᵥ p).1.val = p.1.val + 1 := by
          change (1 + p.1).val = p.1.val + 1; rw [ZMod.val_add]; change (1 + p.1.val) % 6 = p.1.val + 1; omega
        have h2v : (v11 +ᵥ p).2.val = p.2.val + 1 := by
          change (1 + p.2).val = p.2.val + 1; rw [ZMod.val_add]; change (1 + p.2.val) % 6 = p.2.val + 1; omega
        dsimp only [d1] at hpc; omega
      exact Finset.card_pos.mpr ⟨v11 +ᵥ p, mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨p, hpB, rfl⟩, hnext_nB⟩, hnext_d⟩⟩
    calc S1.card = ∑ _c ∈ S1, 1 := by simp
      _ ≤ ∑ c ∈ S1, (((v11 +ᵥ B') \ B').filter fun p => p.1.val + 3 - p.2.val = c).card :=
          Finset.sum_le_sum hper
      _ ≤ ∑ c ∈ Finset.range 7, (((v11 +ᵥ B') \ B').filter fun p => p.1.val + 3 - p.2.val = c).card := by
          apply Finset.sum_le_sum_of_subset
          intro c hc; rcases mem_image.mp hc with ⟨p, hp, rfl⟩
          have := hsub p hp; simp only [mem_range, d1]; omega
      _ ≤ ((v11 +ᵥ B') \ B').card := by
          have hdisj : (Finset.range 7 : Set ℕ).PairwiseDisjoint
              (fun c => ((v11 +ᵥ B') \ B').filter fun p => p.1.val + 3 - p.2.val = c) := by
            intro c1 _ c2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ => Finset.filter_subset _ _)
  have h1_ge5 : 5 ≤ ((v11 +ᵥ B') \ B').card := by
    by_contra hlt
    have hS1_le4 : S1.card ≤ 4 := by omega
    let cap1 : ℕ → ℕ := fun c => if c ≤ 3 then c + 1 else 7 - c
    have hfib_le : ∀ c ∈ S1, (B'.filter fun p => d1 p = c).card ≤ cap1 c := by
      intro c _
      have hinj : Set.InjOn (fun p : ZMod 6 × ZMod 6 => p.1.val) (B'.filter fun p => d1 p = c) := by
        intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        have h1s := hsub p1 (mem_filter.mp hp1).1; have h2s := hsub p2 (mem_filter.mp hp2).1
        have h1c := (mem_filter.mp hp1).2; have h2c := (mem_filter.mp hp2).2
        dsimp only [d1] at h1c h2c
        have hv2 : p1.2.val = p2.2.val := by omega
        exact Prod.ext (ZMod.val_injective 6 heq) (ZMod.val_injective 6 hv2)
      have himg : (B'.filter fun p => d1 p = c).image (fun p => p.1.val) ⊆
          if c ≤ 3 then Finset.range (c + 1) else Finset.Ico (c - 3) 4 := by
        intro u hu; rcases mem_image.mp hu with ⟨p, hp, rfl⟩
        have hps := hsub p (mem_filter.mp hp).1; have hpc := (mem_filter.mp hp).2
        dsimp only [d1] at hpc
        split_ifs with hc3
        · simp only [mem_range]; omega
        · simp only [mem_Ico]; omega
      have hc := Finset.card_le_card himg
      rw [Finset.card_image_of_injOn hinj] at hc
      refine hc.trans (le_of_eq ?_)
      split_ifs with hc3
      · simp [cap1, hc3]
      · simp [cap1, hc3]; omega
    have hB_le : B'.card ≤ ∑ c ∈ S1, cap1 c := by
      rw [Finset.card_eq_sum_card_fiberwise (f := d1) (t := S1) (fun p hp => mem_image_of_mem d1 hp)]
      exact Finset.sum_le_sum hfib_le
    have hS1_sub : S1 ⊆ Finset.range 7 := by
      intro c hc; rcases mem_image.mp hc with ⟨p, hp, rfl⟩
      have := hsub p hp; simp only [mem_range, d1]; omega
    have hsum_le12 : ∑ c ∈ S1, cap1 c ≤ 12 := by
      have htot : ∑ c ∈ Finset.range 7, cap1 c = 16 := by decide
      let M := Finset.range 7 \ S1
      have hcomp : 3 ≤ M.card := by
        change 3 ≤ (Finset.range 7 \ S1).card
        rw [Finset.card_sdiff_of_subset hS1_sub, Finset.card_range]; omega
      have hmiss : 4 ≤ ∑ c ∈ M, cap1 c := by
        let Msmall := M.filter fun c => c = 0 ∨ c = 6
        let Mbig := M.filter fun c => ¬ (c = 0 ∨ c = 6)
        have hMs_le : Msmall.card ≤ 2 := by
          have : Msmall ⊆ {0, 6} := fun c hc => by rcases (mem_filter.mp hc).2 with rfl | rfl <;> simp
          exact (Finset.card_le_card this).trans (by decide)
        have hpart := Finset.card_filter_add_card_filter_not (s := M) (p := fun c => c = 0 ∨ c = 6)
        change Msmall.card + Mbig.card = M.card at hpart
        have hMbig_ge : 1 ≤ Mbig.card := by omega
        have hsplit := Finset.sum_filter_add_sum_filter_not M (fun c => c = 0 ∨ c = 6) cap1
        change ∑ c ∈ Msmall, cap1 c + ∑ c ∈ Mbig, cap1 c = ∑ c ∈ M, cap1 c at hsplit
        have h1 : Msmall.card ≤ ∑ c ∈ Msmall, cap1 c := by
          calc Msmall.card = ∑ _c ∈ Msmall, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun c hc => by
              have hcr : c ∈ Finset.range 7 := (mem_sdiff.mp (mem_filter.mp hc).1).1
              simp only [mem_range] at hcr; dsimp only [cap1]; split_ifs <;> omega
        have h2 : 2 * Mbig.card ≤ ∑ c ∈ Mbig, cap1 c := by
          calc 2 * Mbig.card = ∑ _c ∈ Mbig, 2 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun c hc => by
              have hcr : c ∈ Finset.range 7 := (mem_sdiff.mp (mem_filter.mp hc).1).1
              have hne := (mem_filter.mp hc).2
              simp only [mem_range] at hcr; dsimp only [cap1]; split_ifs <;> omega
        omega
      have hadd := Finset.sum_sdiff hS1_sub (f := cap1)
      change ∑ c ∈ M, cap1 c + ∑ c ∈ S1, cap1 c = ∑ c ∈ Finset.range 7, cap1 c at hadd
      omega
    omega
  -- Now exact same argument for (1, 5) using anti-diagonals d2(u, v) = u.val + v.val ∈ range 7!
  let d2 : ZMod 6 × ZMod 6 → ℕ := fun p => p.1.val + p.2.val
  let S2 : Finset ℕ := B'.image d2
  have hS2_le : S2.card ≤ ((v15 +ᵥ B') \ B').card := by
    have hdisj_all : ∀ c₁ c₂ : ℕ, c₁ ∈ S2 → c₂ ∈ S2 → c₁ ≠ c₂ →
        Disjoint (((v15 +ᵥ B') \ B').filter fun p => (p.1.val + p.2.val) % 6 = c₁ % 6 ∧
            (c₁ = 0 → p = (1, 5)) ∧ (c₁ = 6 → p = (4, 2)))
          (((v15 +ᵥ B') \ B').filter fun p => (p.1.val + p.2.val) % 6 = c₂ % 6 ∧
            (c₂ = 0 → p = (1, 5)) ∧ (c₂ = 6 → p = (4, 2))) := by
      intro c1 c2 hc1 hc2 hne
      rcases mem_image.mp hc1 with ⟨p1, hp1, rfl⟩
      rcases mem_image.mp hc2 with ⟨p2, hp2, rfl⟩
      have h1 := hsub p1 hp1; have h2 := hsub p2 hp2
      rw [Finset.disjoint_left]; intro p hA hB
      have hAm := (mem_filter.mp hA).2; have hBm := (mem_filter.mp hB).2
      dsimp only [d2] at hne hAm hBm
      by_cases h06 : (p1.1.val + p1.2.val = 0 ∧ p2.1.val + p2.2.val = 6) ∨
          (p1.1.val + p1.2.val = 6 ∧ p2.1.val + p2.2.val = 0)
      · rcases h06 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have : ((1 : ZMod 6), (5 : ZMod 6)) = (4, 2) := (hAm.2.1 e1).symm.trans (hBm.2.2 e2)
          revert this; decide
        · have : ((4 : ZMod 6), (2 : ZMod 6)) = (1, 5) := (hAm.2.2 e1).symm.trans (hBm.2.1 e2)
          revert this; decide
      · omega
    have hper' : ∀ c ∈ S2, 1 ≤ (((v15 +ᵥ B') \ B').filter fun p =>
        (p.1.val + p.2.val) % 6 = c % 6 ∧ (c = 0 → p = (1, 5)) ∧ (c = 6 → p = (4, 2))).card := by
      intro c hc
      let F := B'.filter fun p => d2 p = c
      have hFne : F.Nonempty := by
        rcases mem_image.mp hc with ⟨p, hp, rfl⟩; exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
      obtain ⟨p, hpF, hpmax⟩ := Finset.exists_max_image F (fun p => p.1.val) hFne
      have hpB : p ∈ B' := (mem_filter.mp hpF).1
      have hpc : d2 p = c := (mem_filter.mp hpF).2
      have hp1 : p.1.val ≤ 3 := (hsub p hpB).1; have hp2 : p.2.val ≤ 3 := (hsub p hpB).2
      have hnext_nB : v15 +ᵥ p ∉ B' := by
        intro hm
        have h1v : (v15 +ᵥ p).1.val = p.1.val + 1 := by
          change (1 + p.1).val = p.1.val + 1; rw [ZMod.val_add]; change (1 + p.1.val) % 6 = p.1.val + 1; omega
        have hm1 := (hsub _ hm).1; have hm2 := (hsub _ hm).2
        by_cases hp20 : p.2.val = 0
        · have h2v : (v15 +ᵥ p).2.val = 5 := by
            change (5 + p.2).val = 5; rw [ZMod.val_add]; change (5 + p.2.val) % 6 = 5; omega
          omega
        · have h2v : (v15 +ᵥ p).2.val = p.2.val - 1 := by
            change (5 + p.2).val = p.2.val - 1; rw [ZMod.val_add]; change (5 + p.2.val) % 6 = p.2.val - 1; omega
          dsimp only [d2] at hpc
          have hnextF : v15 +ᵥ p ∈ F := mem_filter.mpr ⟨hm, by dsimp only [d2]; omega⟩
          have hle := hpmax _ hnextF; omega
      have hnext_d : ((v15 +ᵥ p).1.val + (v15 +ᵥ p).2.val) % 6 = c % 6 := by
        have h1v : (v15 +ᵥ p).1.val = p.1.val + 1 := by
          change (1 + p.1).val = p.1.val + 1; rw [ZMod.val_add]; change (1 + p.1.val) % 6 = p.1.val + 1; omega
        have h2v : (v15 +ᵥ p).2.val = (5 + p.2.val) % 6 := by
          change (5 + p.2).val = (5 + p.2.val) % 6; rw [ZMod.val_add]; rfl
        dsimp only [d2] at hpc; omega
      refine Finset.card_pos.mpr ⟨v15 +ᵥ p, mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨p, hpB, rfl⟩, hnext_nB⟩, hnext_d, ?_, ?_⟩⟩
      · intro hc0; dsimp only [d2] at hpc
        have hp10 : p.1 = 0 := ZMod.val_injective 6 (by change p.1.val = 0; omega)
        have hp20 : p.2 = 0 := ZMod.val_injective 6 (by change p.2.val = 0; omega)
        have hp0 : p = (0, 0) := Prod.ext hp10 hp20
        rw [hp0]; decide
      · intro hc6; dsimp only [d2] at hpc
        have hp13 : p.1 = 3 := ZMod.val_injective 6 (by change p.1.val = 3; omega)
        have hp23 : p.2 = 3 := ZMod.val_injective 6 (by change p.2.val = 3; omega)
        have hp3 : p = (3, 3) := Prod.ext hp13 hp23
        rw [hp3]; decide
    calc S2.card = ∑ _c ∈ S2, 1 := by simp
      _ ≤ ∑ c ∈ S2, (((v15 +ᵥ B') \ B').filter fun p =>
            (p.1.val + p.2.val) % 6 = c % 6 ∧ (c = 0 → p = (1, 5)) ∧ (c = 6 → p = (4, 2))).card :=
          Finset.sum_le_sum hper'
      _ = (S2.biUnion fun c => ((v15 +ᵥ B') \ B').filter fun p =>
            (p.1.val + p.2.val) % 6 = c % 6 ∧ (c = 0 → p = (1, 5)) ∧ (c = 6 → p = (4, 2))).card :=
          (Finset.card_biUnion fun c1 hc1 c2 hc2 hne => hdisj_all c1 c2 hc1 hc2 hne).symm
      _ ≤ ((v15 +ᵥ B') \ B').card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have h2_ge5 : 5 ≤ ((v15 +ᵥ B') \ B').card := by
    by_contra hlt
    have hS2_le4 : S2.card ≤ 4 := by omega
    let cap2 : ℕ → ℕ := fun c => if c ≤ 3 then c + 1 else 7 - c
    have hfib_le : ∀ c ∈ S2, (B'.filter fun p => d2 p = c).card ≤ cap2 c := by
      intro c _
      have hinj : Set.InjOn (fun p : ZMod 6 × ZMod 6 => p.1.val) (B'.filter fun p => d2 p = c) := by
        intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        have h1c := (mem_filter.mp hp1).2; have h2c := (mem_filter.mp hp2).2
        dsimp only [d2] at h1c h2c
        exact Prod.ext (ZMod.val_injective 6 heq) (ZMod.val_injective 6 (by omega))
      have himg : (B'.filter fun p => d2 p = c).image (fun p => p.1.val) ⊆
          if c ≤ 3 then Finset.range (c + 1) else Finset.Ico (c - 3) 4 := by
        intro u hu; rcases mem_image.mp hu with ⟨p, hp, rfl⟩
        have hps := hsub p (mem_filter.mp hp).1; have hpc := (mem_filter.mp hp).2
        dsimp only [d2] at hpc
        split_ifs with hc3
        · simp only [mem_range]; omega
        · simp only [mem_Ico]; omega
      have hc := Finset.card_le_card himg
      rw [Finset.card_image_of_injOn hinj] at hc
      refine hc.trans (le_of_eq ?_)
      split_ifs with hc3
      · simp [cap2, hc3]
      · simp [cap2, hc3]; omega
    have hB_le : B'.card ≤ ∑ c ∈ S2, cap2 c := by
      rw [Finset.card_eq_sum_card_fiberwise (f := d2) (t := S2) (fun p hp => mem_image_of_mem d2 hp)]
      exact Finset.sum_le_sum hfib_le
    have hS2_sub : S2 ⊆ Finset.range 7 := by
      intro c hc; rcases mem_image.mp hc with ⟨p, hp, rfl⟩
      have := hsub p hp; simp only [mem_range, d2]; omega
    have hsum_le12 : ∑ c ∈ S2, cap2 c ≤ 12 := by
      have htot : ∑ c ∈ Finset.range 7, cap2 c = 16 := by decide
      let M := Finset.range 7 \ S2
      have hcomp : 3 ≤ M.card := by
        change 3 ≤ (Finset.range 7 \ S2).card
        rw [Finset.card_sdiff_of_subset hS2_sub, Finset.card_range]; omega
      have hmiss : 4 ≤ ∑ c ∈ M, cap2 c := by
        let Msmall := M.filter fun c => c = 0 ∨ c = 6
        let Mbig := M.filter fun c => ¬ (c = 0 ∨ c = 6)
        have hMs_le : Msmall.card ≤ 2 := by
          have : Msmall ⊆ {0, 6} := fun c hc => by rcases (mem_filter.mp hc).2 with rfl | rfl <;> simp
          exact (Finset.card_le_card this).trans (by decide)
        have hpart := Finset.card_filter_add_card_filter_not (s := M) (p := fun c => c = 0 ∨ c = 6)
        change Msmall.card + Mbig.card = M.card at hpart
        have hMbig_ge : 1 ≤ Mbig.card := by omega
        have hsplit := Finset.sum_filter_add_sum_filter_not M (fun c => c = 0 ∨ c = 6) cap2
        change ∑ c ∈ Msmall, cap2 c + ∑ c ∈ Mbig, cap2 c = ∑ c ∈ M, cap2 c at hsplit
        have h1 : Msmall.card ≤ ∑ c ∈ Msmall, cap2 c := by
          calc Msmall.card = ∑ _c ∈ Msmall, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun c hc => by
              have hcr : c ∈ Finset.range 7 := (mem_sdiff.mp (mem_filter.mp hc).1).1
              simp only [mem_range] at hcr; dsimp only [cap2]; split_ifs <;> omega
        have h2 : 2 * Mbig.card ≤ ∑ c ∈ Mbig, cap2 c := by
          calc 2 * Mbig.card = ∑ _c ∈ Mbig, 2 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun c hc => by
              have hcr : c ∈ Finset.range 7 := (mem_sdiff.mp (mem_filter.mp hc).1).1
              have hne := (mem_filter.mp hc).2
              simp only [mem_range] at hcr; dsimp only [cap2]; split_ifs <;> omega
        omega
      have hadd := Finset.sum_sdiff hS2_sub (f := cap2)
      change ∑ c ∈ M, cap2 c + ∑ c ∈ S2, cap2 c = ∑ c ∈ Finset.range 7, cap2 c at hadd
      omega
    omega
  exact ⟨h1_ge5, h2_ge5⟩

private lemma zmod6_dir_quot_equiv (H : AddSubgroup (ZMod 6 × ZMod 6))
    (hH_card_nat : Nat.card H = 6) :
    Nonempty ((ZMod 6 × ZMod 6) ⧸ H ≃+ ZMod 6) := by
  classical
  have hH_card : Fintype.card H = 6 := by rw [← Nat.card_eq_fintype_card]; exact hH_card_nat
  have hQ_card : Fintype.card ((ZMod 6 × ZMod 6) ⧸ H) = 6 := by
    have hlag : Fintype.card (ZMod 6 × ZMod 6) = Fintype.card ((ZMod 6 × ZMod 6) ⧸ H) * Fintype.card H := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    have hc36 : Fintype.card (ZMod 6 × ZMod 6) = 36 := by decide
    rw [hc36, hH_card] at hlag; omega
  have hQ_rk := hasRankLeTwo_quotient (hasRankLeTwo_zmod_prod 6) H
  obtain ⟨hdQ, heQ, hdeQ, hcardQ, ⟨eqvQ⟩⟩ := rankLeTwo_params hQ_rk
  have hdQ1 : coExp ((ZMod 6 × ZMod 6) ⧸ H) = 1 := by
    have hle : coExp ((ZMod 6 × ZMod 6) ⧸ H) ≤ AddMonoid.exponent ((ZMod 6 × ZMod 6) ⧸ H) :=
      Nat.le_of_dvd (by omega) hdeQ
    rcases hdeQ with ⟨q, hq⟩
    have : coExp ((ZMod 6 × ZMod 6) ⧸ H) * coExp ((ZMod 6 × ZMod 6) ⧸ H) ≤ 6 := by nlinarith only [hle, hcardQ, hQ_card]
    have : coExp ((ZMod 6 × ZMod 6) ⧸ H) ≤ 2 := by nlinarith only [this]
    by_cases h2 : coExp ((ZMod 6 × ZMod 6) ⧸ H) = 2
    · rw [h2] at hq hcardQ; omega
    · omega
  have heQ6 : AddMonoid.exponent ((ZMod 6 × ZMod 6) ⧸ H) = 6 := by
    rw [hQ_card, hdQ1, one_mul] at hcardQ; exact hcardQ.symm
  rw [hdQ1, heQ6] at eqvQ
  exact ⟨eqvQ.trans
    { toFun := Prod.snd
      invFun := fun z => (0, z)
      left_inv := fun ⟨a, b⟩ => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }⟩

private lemma zmod6_dir_exit_le1 (B : Finset (ZMod 6 × ZMod 6))
    (H : AddSubgroup (ZMod 6 × ZMod 6))
    [Fintype ((ZMod 6 × ZMod 6) ⧸ H)] [DecidableEq ((ZMod 6 × ZMod 6) ⧸ H)]
    (φ : (ZMod 6 × ZMod 6) ⧸ H ≃+ ZMod 6)
    (y : ZMod 6 × ZMod 6) (hBbd : ((y +ᵥ B) \ B).card ≤ 4)
    (hpair_ge5 : ∀ g₁ ∈ (Finset.univ.filter fun g : (ZMod 6 × ZMod 6) ⧸ H =>
        0 < (B.filter fun b => QuotientAddGroup.mk' H b = g).card),
      ∀ g₂ ∈ (Finset.univ.filter fun g : (ZMod 6 × ZMod 6) ⧸ H =>
        0 < (B.filter fun b => QuotientAddGroup.mk' H b = g).card),
      g₁ ≠ g₂ → 5 ≤ (B.filter fun b => QuotientAddGroup.mk' H b = g₁).card +
        (B.filter fun b => QuotientAddGroup.mk' H b = g₂).card) :
    let π := QuotientAddGroup.mk' H
    let supp := Finset.univ.filter fun g : (ZMod 6 × ZMod 6) ⧸ H => 0 < (B.filter fun b => π b = g).card
    let supp6 := supp.image φ
    (supp6.filter fun q => q + φ (π y) ∉ supp6).card ≤ 1 := by
  dsimp only
  let π := QuotientAddGroup.mk' H
  let f : (ZMod 6 × ZMod 6) ⧸ H → ℕ := fun g => (B.filter fun b => π b = g).card
  let supp := Finset.univ.filter fun g : (ZMod 6 × ZMod 6) ⧸ H => 0 < f g
  let supp6 := supp.image φ
  let E := supp.filter fun g => g + π y ∉ supp
  have hE_eq : (supp6.filter fun q => q + φ (π y) ∉ supp6).card = E.card := by
    symm
    refine Finset.card_bij (fun g _ => φ g) ?_ (fun _ _ _ _ h => φ.injective h) ?_
    · intro g hg
      rcases mem_filter.mp hg with ⟨hgS, hgn⟩
      refine mem_filter.mpr ⟨mem_image_of_mem φ hgS, fun hm => hgn ?_⟩
      rcases mem_image.mp hm with ⟨g', hg', heq⟩
      rw [← map_add] at heq; rwa [← φ.injective heq]
    · intro q hq
      rcases mem_filter.mp hq with ⟨hqS, hqn⟩
      rcases mem_image.mp hqS with ⟨g, hgS, rfl⟩
      refine ⟨g, mem_filter.mpr ⟨hgS, fun hm => hqn ?_⟩, rfl⟩
      rw [← map_add]; exact mem_image_of_mem φ hm
  rw [hE_eq]
  have hE_sum : ∑ g ∈ E, f g ≤ 4 := by
    have hfib : ∀ g ∈ E, f g ≤ (((y +ᵥ B) \ B).filter fun z => π z = g + π y).card := by
      intro g hgE
      have hsub : (B.filter fun b => π b = g).image (fun b => y + b) ⊆
          ((y +ᵥ B) \ B).filter fun z => π z = g + π y := by
        intro z hz; rcases mem_image.mp hz with ⟨b, hb, rfl⟩
        have hbB : b ∈ B := (mem_filter.mp hb).1
        have hbπ : π b = g := (mem_filter.mp hb).2
        have hgn : g + π y ∉ supp := (mem_filter.mp hgE).2
        have hπyb : π (y + b) = g + π y := by rw [map_add, hbπ, add_comm]
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨b, hbB, rfl⟩, fun hybB => hgn ?_⟩, hπyb⟩
        exact mem_filter.mpr ⟨mem_univ _, Finset.card_pos.mpr ⟨y + b, mem_filter.mpr ⟨hybB, hπyb⟩⟩⟩
      calc f g = ((B.filter fun b => π b = g).image (fun b => y + b)).card :=
            (Finset.card_image_of_injective _ (add_right_injective y)).symm
        _ ≤ _ := Finset.card_le_card hsub
    calc ∑ g ∈ E, f g
        ≤ ∑ g ∈ E, (((y +ᵥ B) \ B).filter fun z => π z = g + π y).card := Finset.sum_le_sum hfib
      _ = ∑ q ∈ E.image (fun g => g + π y), (((y +ᵥ B) \ B).filter fun z => π z = q).card :=
          (Finset.sum_image (f := fun q => (((y +ᵥ B) \ B).filter fun z => π z = q).card)
            fun _ _ _ _ h => add_right_cancel h).symm
      _ ≤ ∑ q ∈ Finset.univ, (((y +ᵥ B) \ B).filter fun z => π z = q).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ((y +ᵥ B) \ B).card := (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
      _ ≤ 4 := hBbd
  by_contra hge2
  obtain ⟨g1, hg1, g2, hg2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  have hsub2 : ({g1, g2} : Finset _) ⊆ E := by
    intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> assumption
  have h1 := Finset.sum_le_sum_of_subset (f := f) hsub2
  rw [Finset.sum_pair hne] at h1
  have h2 := hpair_ge5 g1 (mem_filter.mp hg1).1 g2 (mem_filter.mp hg2).1 hne
  change 5 ≤ f g1 + f g2 at h2
  omega

private lemma zmod6_dir_prop_aux (X A : Finset (ZMod 6 × ZMod 6))
    (hX0 : (0 : ZMod 6 × ZMod 6) ∉ X) (hXgen : AddSubgroup.closure (X : Set (ZMod 6 × ZMod 6)) = ⊤)
    (hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 4) (hA_big : 16 < A.card) (hB_ge13 : 13 ≤ (Finset.univ \ A).card)
    (x₀ : ZMod 6 × ZMod 6) (hx₀X : x₀ ∈ X)
    (H : AddSubgroup (ZMod 6 × ZMod 6))
    (hH_def : H = AddSubgroup.closure (({x₀} : Finset (ZMod 6 × ZMod 6)) : Set (ZMod 6 × ZMod 6)))
    (hH_card_nat : Nat.card H = 6)
    (φ : (ZMod 6 × ZMod 6) ⧸ H ≃+ ZMod 6) :
    ∃ r : ZMod 6,
      (∀ b ∈ Finset.univ \ A,
        φ (QuotientAddGroup.mk' H b) ∈ ({r, r + 1, r + 2, r + 3} : Finset (ZMod 6))) ∧
      (∀ y ∈ X, let q := φ (QuotientAddGroup.mk' H y); q = 0 ∨ q = 1 ∨ q = 5) := by
  classical
  let B := Finset.univ \ A
  have hBbd : ∀ x ∈ X, ((x +ᵥ B) \ B).card ≤ 4 := fun x hx => by
    rw [card_vadd_sdiff_compl]; exact hXbd x hx
  have hH_card : Fintype.card H = 6 := by rw [← Nat.card_eq_fintype_card]; exact hH_card_nat
  have hQ_card : Fintype.card ((ZMod 6 × ZMod 6) ⧸ H) = 6 := by
    rw [Fintype.card_congr φ.toEquiv]; decide
  obtain ⟨_, hsupp_le4, hf_le4, _⟩ := boundary_compl_decomp 4 (by omega) X {x₀} A hX0 hXgen
    (Finset.singleton_subset_iff.mpr hx₀X) hXbd H hH_def (by omega) (by omega) hA_big
  let π := QuotientAddGroup.mk' H
  let f : (ZMod 6 × ZMod 6) ⧸ H → ℕ := fun g => (B.filter fun b => π b = g).card
  let supp := Finset.univ.filter fun g => 0 < f g
  change supp.card ≤ 4 at hsupp_le4
  change ∀ g, f g ≤ 4 at hf_le4
  have hB_sum : B.card = ∑ g ∈ supp, f g := by
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => mem_univ _)]
    symm; apply Finset.sum_subset (Finset.subset_univ supp)
    intro g _ hgn; simp only [supp, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hgn; exact hgn
  have hsupp4 : supp.card = 4 := by
    by_contra hne
    have hle3 : supp.card ≤ 3 := by omega
    have hle12 : B.card ≤ 12 := by
      calc B.card = ∑ g ∈ supp, f g := hB_sum
        _ ≤ ∑ _g ∈ supp, 4 := Finset.sum_le_sum fun g _ => hf_le4 g
        _ = supp.card * 4 := by simp
        _ ≤ 12 := by omega
    change 13 ≤ B.card at hB_ge13; omega
  have hpair_ge5 : ∀ g₁ ∈ supp, ∀ g₂ ∈ supp, g₁ ≠ g₂ → 5 ≤ f g₁ + f g₂ := by
    intro g₁ hg1 g₂ hg2 hne
    have hsub : ({g₁, g₂} : Finset _) ⊆ supp := by
      intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> assumption
    have hadd := Finset.sum_sdiff hsub (f := f)
    rw [Finset.sum_pair hne] at hadd
    have hrest_card : (supp \ {g₁, g₂}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hsupp4, Finset.card_pair hne]
    have hrest_le8 : ∑ g ∈ supp \ {g₁, g₂}, f g ≤ 8 := by
      calc _ ≤ ∑ _g ∈ supp \ {g₁, g₂}, 4 := Finset.sum_le_sum fun g _ => hf_le4 g
        _ = 8 := by simp [hrest_card]
    change 13 ≤ B.card at hB_ge13; omega
  let supp6 : Finset (ZMod 6) := supp.image φ
  have hsupp6_card : supp6.card = 4 := by rw [Finset.card_image_of_injective _ φ.injective, hsupp4]
  have hexit_le1 : ∀ y ∈ X, (supp6.filter fun q => q + φ (π y) ∉ supp6).card ≤ 1 :=
    fun y hyX => zmod6_dir_exit_le1 B H φ y (hBbd y hyX) hpair_ge5
  have hX_gen6 : ∀ K : AddSubgroup (ZMod 6), (∀ y ∈ X, φ (π y) ∈ K) → (1 : ZMod 6) ∈ K := by
    intro K hXK
    obtain ⟨q', hq'⟩ := φ.surjective (1 : ZMod 6)
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective H q'
    have hx_cl : x ∈ AddSubgroup.closure (X : Set (ZMod 6 × ZMod 6)) := hXgen ▸ trivial
    have hmem : φ (π x) ∈ K := AddSubgroup.closure_induction
      (fun y hy => hXK y hy)
      (by rw [map_zero, map_zero]; exact K.zero_mem)
      (fun _ _ _ _ ha hb => by rw [map_add, map_add]; exact K.add_mem ha hb)
      (fun _ _ ha => by rw [map_neg, map_neg]; exact K.neg_mem ha)
      hx_cl
    rwa [show π x = q' from hx, hq'] at hmem
  rcases zmod6_supp_trichotomy supp6 hsupp6_card with ⟨⟨r, hreq⟩, hq15⟩ | hq3 | hq24
  · refine ⟨r, ?_, ?_⟩
    · intro b hb
      have hpos : 0 < f (π b) := Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, rfl⟩⟩
      rw [← hreq]; exact mem_image_of_mem φ (mem_filter.mpr ⟨mem_univ _, hpos⟩)
    · intro y hy
      by_cases h0q : φ (π y) = 0
      · exact Or.inl h0q
      · exact Or.inr (hq15 _ h0q (hexit_le1 y hy))
  · exfalso
    have h1mem : (1 : ZMod 6) ∈ AddSubgroup.zmultiples (3 : ZMod 6) := hX_gen6 _ fun y hy => by
      by_cases h0q : φ (π y) = 0
      · rw [h0q]; exact AddSubgroup.zero_mem _
      · rw [hq3 _ h0q (hexit_le1 y hy)]; exact AddSubgroup.mem_zmultiples 3
    rcases h1mem with ⟨z, hz⟩
    dsimp only at hz
    have : (2 : ℤ) • (1 : ZMod 6) = 0 := by
      calc (2 : ℤ) • (1 : ZMod 6) = (2 : ℤ) • (z • (3 : ZMod 6)) := by rw [hz]
        _ = z • ((2 : ℤ) • (3 : ZMod 6)) := by rw [← mul_zsmul, mul_comm, mul_zsmul]
        _ = z • (0 : ZMod 6) := by rw [show (2 : ℤ) • (3 : ZMod 6) = 0 by decide]
        _ = 0 := smul_zero z
    revert this; decide
  · exfalso
    have h1mem : (1 : ZMod 6) ∈ AddSubgroup.zmultiples (2 : ZMod 6) := hX_gen6 _ fun y hy => by
      by_cases h0q : φ (π y) = 0
      · rw [h0q]; exact AddSubgroup.zero_mem _
      · rcases hq24 _ h0q (hexit_le1 y hy) with h | h <;> rw [h]
        · exact AddSubgroup.mem_zmultiples 2
        · exact ⟨2, by decide⟩
    rcases h1mem with ⟨z, hz⟩
    dsimp only at hz
    have : (3 : ℤ) • (1 : ZMod 6) = 0 := by
      calc (3 : ℤ) • (1 : ZMod 6) = (3 : ℤ) • (z • (2 : ZMod 6)) := by rw [hz]
        _ = z • ((3 : ℤ) • (2 : ZMod 6)) := by rw [← mul_zsmul, mul_comm, mul_zsmul]
        _ = z • (0 : ZMod 6) := by rw [show (3 : ℤ) • (2 : ZMod 6) = 0 by decide]
        _ = 0 := smul_zero z
    revert this; decide

private lemma zmod6_dir_prop (X A : Finset (ZMod 6 × ZMod 6))
    (hX0 : (0 : ZMod 6 × ZMod 6) ∉ X) (hXgen : AddSubgroup.closure (X : Set (ZMod 6 × ZMod 6)) = ⊤)
    (hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 4) (hA_big : 16 < A.card) (hB_ge13 : 13 ≤ (Finset.univ \ A).card)
    (x₀ : ZMod 6 × ZMod 6) (hx₀X : x₀ ∈ X) (hord6 : addOrderOf x₀ = 6) :
    ∃ (φ : (ZMod 6 × ZMod 6) ⧸ AddSubgroup.zmultiples x₀ ≃+ ZMod 6) (r : ZMod 6),
      (∀ b ∈ Finset.univ \ A,
        φ (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) b) ∈ ({r, r + 1, r + 2, r + 3} : Finset (ZMod 6))) ∧
      (∀ y ∈ X, let q := φ (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) y); q = 0 ∨ q = 1 ∨ q = 5) := by
  have hcard : Nat.card (AddSubgroup.zmultiples x₀) = 6 := by rw [Nat.card_zmultiples, hord6]
  obtain ⟨φ⟩ := zmod6_dir_quot_equiv (AddSubgroup.zmultiples x₀) hcard
  obtain ⟨r, hr1, hr2⟩ := zmod6_dir_prop_aux X A hX0 hXgen hXbd hA_big hB_ge13 x₀ hx₀X
    (AddSubgroup.zmultiples x₀) (by simp [AddSubgroup.zmultiples_eq_closure]) hcard φ
  exact ⟨φ, r, hr1, hr2⟩

private lemma zmod6_shift_box (s r u : ZMod 6) (hs : s = 1 ∨ s = 5)
    (hu : u * s ∈ ({r, r + 1, r + 2, r + 3} : Finset (ZMod 6))) :
    ((-(if s = 1 then r else -r - 3)) + u).val ≤ 3 := by
  revert s r u hs hu; decide

private lemma zmod6_sq_six_smul (p : ZMod 6 × ZMod 6) : 6 • p = 0 := by
  rcases p with ⟨u, v⟩; revert u v; decide

/-- ZMod 6 x ZMod 6, length 8 boundary case: |subseqSums a| <= 23 with boundary <= 4, not Bad3,
all orders >= 3 is impossible! -/
lemma zmod6_sq_len8_boundary (a : Fin 8 → ZMod 6 × ZMod 6)
    (h0 : 0 ∉ subseqSums a) (hgen : AddSubgroup.closure (Set.range a) = ⊤)
    (hnotbad3 : ¬ Bad3 a) (hno2 : ∀ i : Fin 8, addOrderOf (a i) ≠ 2)
    (hbd : ∀ i : Fin 8, ((a i +ᵥ subseqSums a) \ subseqSums a).card ≤ 4)
    (hA_big : 16 < (subseqSums a).card)
    (hA_le23 : (subseqSums a).card ≤ 23) : False := by
  classical
  let A := subseqSums a
  let B := Finset.univ \ A
  let X := Finset.univ.image a
  have hX0 : (0 : ZMod 6 × ZMod 6) ∉ X := fun hm => by
    rcases mem_image.mp hm with ⟨i, _, hi⟩
    exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using hi⟩)
  have hXgen : AddSubgroup.closure (X : Set (ZMod 6 × ZMod 6)) = ⊤ := by
    have : (X : Set (ZMod 6 × ZMod 6)) = Set.range a := by ext x; simp [X]
    rw [this]; exact hgen
  have hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 4 := fun x hx => by
    rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact hbd i
  have hBbd : ∀ x ∈ X, ((x +ᵥ B) \ B).card ≤ 4 := fun x hx => by
    rw [card_vadd_sdiff_compl]; exact hXbd x hx
  have hB_ge13 : 13 ≤ B.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have hc36 : (Finset.univ : Finset (ZMod 6 × ZMod 6)).card = 36 := by decide
    change B.card + (subseqSums a).card = (Finset.univ : Finset (ZMod 6 × ZMod 6)).card at hadd
    omega
  have hdir_prop := zmod6_dir_prop X A hX0 hXgen hXbd hA_big hB_ge13
  -- Find x₀ ∈ X of order 6
  have hex6 : ∃ x₀ ∈ X, addOrderOf x₀ = 6 := by
    by_contra hall; push Not at hall
    have h3all : ∀ x ∈ X, 3 • x = 0 := by
      intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
      have hnz : a i ≠ 0 := fun e => hX0 (e ▸ hx)
      have hne2 : addOrderOf (a i) ≠ 2 := hno2 i
      have hne6 : addOrderOf (a i) ≠ 6 := hall (a i) hx
      have hdvd6 : addOrderOf (a i) ∣ 6 := addOrderOf_dvd_of_nsmul_eq_zero (zmod6_sq_six_smul (a i))
      have hge2 : 2 ≤ addOrderOf (a i) := addOrderOf_ge_two hnz
      have h3 : addOrderOf (a i) = 3 := by
        have hle6 := Nat.le_of_dvd (by omega) hdvd6
        rcases hdvd6 with ⟨q, hq⟩
        interval_cases h : addOrderOf (a i) <;> omega
      rw [← h3]; exact addOrderOf_nsmul_eq_zero (a i)
    have h3G : ∀ x : ZMod 6 × ZMod 6, 3 • x = 0 := fun x => by
      have hx : x ∈ AddSubgroup.closure (X : Set (ZMod 6 × ZMod 6)) := hXgen ▸ trivial
      have hle : AddSubgroup.closure (X : Set (ZMod 6 × ZMod 6)) ≤ (nsmulAddMonoidHom 3).ker := by
        rw [AddSubgroup.closure_le]; exact h3all
      exact hle hx
    have h1 := h3G (1, 0); revert h1; decide
  rcases hex6 with ⟨x₀, hx₀X, hx₀_ord⟩
  obtain ⟨φ1, r1, hB_r1, hX_r1⟩ := hdir_prop x₀ hx₀X hx₀_ord
  -- Pick y₀ ∈ X outside ⟨x₀⟩ (must exist since ⟨X⟩ = ⊤ and |⟨x₀⟩| = 6 < 36)
  have hex_y₀ : ∃ y₀ ∈ X, y₀ ∉ AddSubgroup.zmultiples x₀ := by
    by_contra hall; push Not at hall
    have hle : AddSubgroup.closure (X : Set (ZMod 6 × ZMod 6)) ≤ AddSubgroup.zmultiples x₀ := by
      rw [AddSubgroup.closure_le]; exact hall
    rw [hXgen] at hle
    have hc36 : Fintype.card (ZMod 6 × ZMod 6) = 36 := by decide
    have hc6 : Fintype.card (AddSubgroup.zmultiples x₀) = 6 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, hx₀_ord]
    have htop : AddSubgroup.zmultiples x₀ = ⊤ := eq_top_iff.mpr hle
    have hc_eq : Fintype.card (ZMod 6 × ZMod 6) = 6 := by
      calc Fintype.card (ZMod 6 × ZMod 6)
          = Fintype.card (⊤ : AddSubgroup (ZMod 6 × ZMod 6)) := (Fintype.card_congr AddSubgroup.topEquiv.toEquiv).symm
        _ = Fintype.card (AddSubgroup.zmultiples x₀) := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, htop]
        _ = 6 := hc6
    omega
  rcases hex_y₀ with ⟨y₀, hy₀X, hy₀_not⟩
  have hy₀_q : φ1 (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) y₀) = 1 ∨
      φ1 (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) y₀) = 5 := by
    rcases hX_r1 y₀ hy₀X with h0q | h15
    · exfalso; apply hy₀_not
      have : QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) y₀ = 0 := φ1.injective (h0q.trans (map_zero φ1).symm)
      exact (QuotientAddGroup.eq_zero_iff y₀).mp this
    · exact h15
  have hord_unit6 : ∀ u : ZMod 6, u = 1 ∨ u = 5 → addOrderOf u = 6 := by
    intro u hu
    rw [addOrderOf_eq_iff (by omega)]
    rcases hu with rfl | rfl
    · refine ⟨by decide, fun m hm hpos => ?_⟩; interval_cases m <;> decide
    · refine ⟨by decide, fun m hm hpos => ?_⟩; interval_cases m <;> decide
  have hy₀_ord : addOrderOf y₀ = 6 := by
    have hdvd6 : addOrderOf y₀ ∣ 6 := addOrderOf_dvd_of_nsmul_eq_zero (zmod6_sq_six_smul y₀)
    have hge6 : 6 ∣ addOrderOf y₀ := by
      have h0q : addOrderOf y₀ • φ1 (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) y₀) = 0 := by
        rw [← map_nsmul, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero, map_zero]
      have hdiv := addOrderOf_dvd_of_nsmul_eq_zero h0q
      rwa [hord_unit6 _ hy₀_q] at hdiv
    exact Nat.dvd_antisymm hdvd6 hge6
  obtain ⟨φ2, r2, hB_r2, hX_r2⟩ := hdir_prop y₀ hy₀X hy₀_ord
  have hq_x₀ : QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) x₀ = 0 :=
    (QuotientAddGroup.eq_zero_iff x₀).mpr (AddSubgroup.mem_zmultiples x₀)
  have hq_y₀ : QuotientAddGroup.mk' (AddSubgroup.zmultiples y₀) y₀ = 0 :=
    (QuotientAddGroup.eq_zero_iff y₀).mpr (AddSubgroup.mem_zmultiples y₀)
  -- Build basis automorphism ψ : ZMod 6 × ZMod 6 ≃+ ZMod 6 × ZMod 6 sending (u, v) ↦ u.val • x₀ + v.val • y₀!
  let ψ_hom : ZMod 6 × ZMod 6 →+ ZMod 6 × ZMod 6 :=
    { toFun := fun p => p.1.val • x₀ + p.2.val • y₀
      map_zero' := by simp
      map_add' := fun p q => by
        change (p.1 + q.1).val • x₀ + (p.2 + q.2).val • y₀ =
          (p.1.val • x₀ + p.2.val • y₀) + (q.1.val • x₀ + q.2.val • y₀)
        have h1 : (p.1 + q.1).val • x₀ = p.1.val • x₀ + q.1.val • x₀ := by
          rw [← add_nsmul, ZMod.val_add]
          have hdiv := Nat.div_add_mod (p.1.val + q.1.val) 6
          conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, zmod6_sq_six_smul x₀, smul_zero, zero_add]
        have h2 : (p.2 + q.2).val • y₀ = p.2.val • y₀ + q.2.val • y₀ := by
          rw [← add_nsmul, ZMod.val_add]
          have hdiv := Nat.div_add_mod (p.2.val + q.2.val) 6
          conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, zmod6_sq_six_smul y₀, smul_zero, zero_add]
        rw [h1, h2]; abel }
  have hψ_inj : Function.Injective ψ_hom := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ h0
    have h0' : u.val • x₀ + v.val • y₀ = 0 := h0
    have hq0 : v.val • φ1 (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) y₀) = 0 := by
      have h1 : φ1 (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) (u.val • x₀ + v.val • y₀)) = 0 := by
        rw [h0', map_zero, map_zero]
      rw [map_add, map_add, map_nsmul, map_nsmul, hq_x₀,
        map_zero, smul_zero, zero_add, map_nsmul, map_nsmul] at h1
      exact h1
    have hv0 : v = 0 := by
      have hdvd6 : 6 ∣ v.val := by
        have hdiv := addOrderOf_dvd_of_nsmul_eq_zero hq0
        rwa [hord_unit6 _ hy₀_q] at hdiv
      have hvlt := v.val_lt
      exact ZMod.val_injective 6 (by change v.val = 0; omega)
    rw [hv0, ZMod.val_zero, zero_smul, add_zero] at h0'
    have hdvd6 : 6 ∣ u.val := by
      have hdiv := addOrderOf_dvd_of_nsmul_eq_zero h0'
      rwa [hx₀_ord] at hdiv
    have hult := u.val_lt
    exact Prod.ext (ZMod.val_injective 6 (by change u.val = 0; omega)) hv0
  let ψ : ZMod 6 × ZMod 6 ≃+ ZMod 6 × ZMod 6 :=
    AddEquiv.ofBijective ψ_hom (Finite.injective_iff_bijective.mp hψ_inj)
  -- Pull back a, B, X via ψ.symm: note ψ (1, 0) = x₀ and ψ (0, 1) = y₀!
  have hψ10 : ψ (1, 0) = x₀ := by
    change (1 : ZMod 6).val • x₀ + (0 : ZMod 6).val • y₀ = x₀
    rw [show (1 : ZMod 6).val = 1 from rfl, show (0 : ZMod 6).val = 0 from rfl]; simp
  have hψ01 : ψ (0, 1) = y₀ := by
    change (0 : ZMod 6).val • x₀ + (1 : ZMod 6).val • y₀ = y₀
    rw [show (0 : ZMod 6).val = 0 from rfl, show (1 : ZMod 6).val = 1 from rfl]; simp
  -- Determine the coordinates of ψ.symm b for b ∈ B and ψ.symm y for y ∈ X!
  have hφ1_ψ : ∀ u v : ZMod 6,
      φ1 (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) (ψ (u, v))) =
        v * φ1 (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) y₀) := by
    intro u v
    change φ1 (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) (u.val • x₀ + v.val • y₀)) = _
    rw [map_add, map_add, map_nsmul, map_nsmul, hq_x₀,
      map_zero, smul_zero, zero_add, map_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have hφ2_ψ : ∀ u v : ZMod 6,
      φ2 (QuotientAddGroup.mk' (AddSubgroup.zmultiples y₀) (ψ (u, v))) =
        u * φ2 (QuotientAddGroup.mk' (AddSubgroup.zmultiples y₀) x₀) := by
    intro u v
    change φ2 (QuotientAddGroup.mk' (AddSubgroup.zmultiples y₀) (u.val • x₀ + v.val • y₀)) = _
    rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, hq_y₀,
      map_zero, smul_zero, add_zero, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have hx₀_q2 : φ2 (QuotientAddGroup.mk' (AddSubgroup.zmultiples y₀) x₀) = 1 ∨
      φ2 (QuotientAddGroup.mk' (AddSubgroup.zmultiples y₀) x₀) = 5 := by
    rcases hX_r2 x₀ hx₀X with h0q | h15
    · exfalso
      have h0' : QuotientAddGroup.mk' (AddSubgroup.zmultiples y₀) x₀ = 0 :=
        φ2.injective (h0q.trans (map_zero φ2).symm)
      have hx₀_in : x₀ ∈ AddSubgroup.zmultiples y₀ := (QuotientAddGroup.eq_zero_iff x₀).mp h0'
      rcases hx₀_in with ⟨z, hz⟩
      dsimp only at hz
      have h1 : ψ (1, - (z : ZMod 6)) = 0 := by
        have : ψ (1, -(z : ZMod 6)) = x₀ + (-(z : ZMod 6)).val • y₀ := by
          change (1 : ZMod 6).val • x₀ + (-(z : ZMod 6)).val • y₀ = _
          rw [show (1 : ZMod 6).val = 1 from rfl, one_smul]
        rw [this]
        have h6y : 6 • y₀ = 0 := zmod6_sq_six_smul y₀
        have hzy : (z : ZMod 6).val • y₀ = z • y₀ := zsmul_eq_zmod_val_nsmul y₀ h6y z
        have hny : (-(z : ZMod 6)).val • y₀ = -((z : ZMod 6).val • y₀) := by
          have : (-(z : ZMod 6)).val • y₀ + (z : ZMod 6).val • y₀ = 0 := by
            rw [← add_nsmul]
            have h6 : 6 ∣ (-(z : ZMod 6)).val + (z : ZMod 6).val := by
              rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp
            rcases h6 with ⟨m, hm⟩
            rw [hm, mul_nsmul, h6y, smul_zero]
          exact eq_neg_of_add_eq_zero_left this
        rw [hny, hzy, hz, add_neg_cancel]
      have hne : ((1 : ZMod 6), -(z : ZMod 6)) ≠ 0 := by intro e; exact (by decide : (1 : ZMod 6) ≠ 0) (congrArg Prod.fst e)
      exact hne (ψ.injective (h1.trans (map_zero ψ).symm))
    · exact h15
  -- Pull back B into ZMod 6 x ZMod 6 and shift into {0,1,2,3}^2!
  let s1 : ZMod 6 := φ2 (QuotientAddGroup.mk' (AddSubgroup.zmultiples y₀) x₀)
  let s2 : ZMod 6 := φ1 (QuotientAddGroup.mk' (AddSubgroup.zmultiples x₀) y₀)
  have hs1 : s1 = 1 ∨ s1 = 5 := hx₀_q2
  have hs2 : s2 = 1 ∨ s2 = 5 := hy₀_q
  let B0 : Finset (ZMod 6 × ZMod 6) := B.image ψ.symm
  have hB0_card : 13 ≤ B0.card := by rw [Finset.card_image_of_injective _ ψ.symm.injective]; exact hB_ge13
  let r_x : ZMod 6 := if s1 = 1 then r2 else -r2 - 3
  let r_y : ZMod 6 := if s2 = 1 then r1 else -r1 - 3
  let B' : Finset (ZMod 6 × ZMod 6) := (-r_x, -r_y) +ᵥ B0
  have hB'_card : 13 ≤ B'.card := by rw [Finset.card_vadd_finset]; exact hB0_card
  have hB'_sub : ∀ p ∈ B', p.1.val ≤ 3 ∧ p.2.val ≤ 3 := by
    intro p hp
    rcases Finset.mem_vadd_finset.mp hp with ⟨q, hq, rfl⟩
    rcases mem_image.mp hq with ⟨b, hbB, rfl⟩
    have hq_eq : ψ (ψ.symm b) = b := ψ.apply_symm_apply b
    have h1 := hB_r2 b hbB
    have h2 := hB_r1 b hbB
    rw [← hq_eq, hφ2_ψ] at h1
    rw [← hq_eq, hφ1_ψ] at h2
    change (ψ.symm b).1 * s1 ∈ _ at h1
    change (ψ.symm b).2 * s2 ∈ _ at h2
    constructor
    · exact zmod6_shift_box s1 r2 (ψ.symm b).1 hs1 h1
    · exact zmod6_shift_box s2 r1 (ψ.symm b).2 hs2 h2
  obtain ⟨hdiag1, hdiag2⟩ := zmod6_box_diagonal B' hB'_sub hB'_card
  -- For any i : Fin 8, let z = ψ.symm (a i); show z ∈ {(1,0), (5,0), (0,1), (0,5)}!
  let a' : Fin 8 → ZMod 6 × ZMod 6 := fun i => ψ.symm (a i)
  have h0' : 0 ∉ subseqSums a' := (zero_notMem_subseqSums_comp_addEquiv ψ.symm a).mpr h0
  have hB'_bd : ∀ i : Fin 8, ((a' i +ᵥ B') \ B').card ≤ 4 := by
    intro i
    have hshift : ((a' i +ᵥ B') \ B').card = ((a' i +ᵥ B0) \ B0).card := by
      refine Finset.card_bij (fun p _ => (r_x, r_y) +ᵥ p) ?_ (fun _ _ _ _ h => add_left_cancel h) ?_
      · intro p hp; rcases mem_sdiff.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_vadd_finset.mp h1 with ⟨q, hq, rfl⟩
        rcases Finset.mem_vadd_finset.mp hq with ⟨w, hw, rfl⟩
        refine mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨w, hw, by ext <;> simp [vadd_eq_add] <;> abel⟩, fun hm => h2 ?_⟩
        refine Finset.mem_vadd_finset.mpr ⟨(r_x, r_y) +ᵥ (a' i +ᵥ ((-r_x, -r_y) +ᵥ w)), hm, ?_⟩
        ext <;> simp [vadd_eq_add]
      · intro p hp; rcases mem_sdiff.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_vadd_finset.mp h1 with ⟨w, hw, rfl⟩
        refine ⟨(-r_x, -r_y) +ᵥ (a' i +ᵥ w), mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr
          ⟨(-r_x, -r_y) +ᵥ w, Finset.mem_vadd_finset.mpr ⟨w, hw, rfl⟩, by ext <;> simp [vadd_eq_add] <;> abel⟩,
          fun hm => h2 ?_⟩, by ext <;> simp [vadd_eq_add]⟩
        rcases Finset.mem_vadd_finset.mp hm with ⟨w', hw', heq⟩
        have : a' i +ᵥ w = w' := by
          have := congrArg (fun z => (r_x, r_y) + z) heq
          ext <;> [have h := congrArg Prod.fst this; have h := congrArg Prod.snd this] <;>
            simp [vadd_eq_add] at h <;> exact h.symm
        rwa [this]
    have hpull : ((a' i +ᵥ B0) \ B0).card = ((a i +ᵥ B) \ B).card := by
      refine Finset.card_bij (fun p _ => ψ p) ?_ (fun _ _ _ _ h => ψ.injective h) ?_
      · intro p hp; rcases mem_sdiff.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_vadd_finset.mp h1 with ⟨q, hq, rfl⟩
        rcases mem_image.mp hq with ⟨b, hbB, rfl⟩
        refine mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨b, hbB, ?_⟩, fun hm => h2 ?_⟩
        · change a i + b = ψ (a' i + ψ.symm b)
          rw [map_add, ψ.apply_symm_apply, ψ.apply_symm_apply]
        · have : a' i +ᵥ ψ.symm b = ψ.symm (ψ (a' i +ᵥ ψ.symm b)) := (ψ.symm_apply_apply _).symm
          rw [this]; exact mem_image_of_mem ψ.symm hm
      · intro z hz; rcases mem_sdiff.mp hz with ⟨h1, h2⟩
        rcases Finset.mem_vadd_finset.mp h1 with ⟨b, hbB, rfl⟩
        refine ⟨ψ.symm (a i +ᵥ b), mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr
          ⟨ψ.symm b, mem_image_of_mem ψ.symm hbB, by rw [vadd_eq_add, ← map_add]; rfl⟩,
          fun hm => h2 ?_⟩, ψ.apply_symm_apply _⟩
        rcases mem_image.mp hm with ⟨b', hb'B, heq⟩
        rwa [← ψ.symm.injective heq]
    rw [hshift, hpull]
    exact hBbd (a i) (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have ha'_axes : ∀ i : Fin 8, a' i = (1, 0) ∨ a' i = (5, 0) ∨ a' i = (0, 1) ∨ a' i = (0, 5) := by
    intro i
    have hiX : a i ∈ X := mem_image.mpr ⟨i, mem_univ _, rfl⟩
    have h1 := hX_r2 (a i) hiX
    have h2 := hX_r1 (a i) hiX
    have heq : ψ (a' i) = a i := ψ.apply_symm_apply (a i)
    rw [← heq, hφ2_ψ] at h1
    rw [← heq, hφ1_ψ] at h2
    change (a' i).1 * s1 = 0 ∨ (a' i).1 * s1 = 1 ∨ (a' i).1 * s1 = 5 at h1
    change (a' i).2 * s2 = 0 ∨ (a' i).2 * s2 = 1 ∨ (a' i).2 * s2 = 5 at h2
    have hu : (a' i).1 = 0 ∨ (a' i).1 = 1 ∨ (a' i).1 = 5 := by
      rcases hs1 with hs | hs <;> rw [hs] at h1
      · revert h1; generalize (a' i).1 = u; revert u; decide
      · revert h1; generalize (a' i).1 = u; revert u; decide
    have hv : (a' i).2 = 0 ∨ (a' i).2 = 1 ∨ (a' i).2 = 5 := by
      rcases hs2 with hs | hs <;> rw [hs] at h2
      · revert h2; generalize (a' i).2 = v; revert v; decide
      · revert h2; generalize (a' i).2 = v; revert v; decide
    have hnz : a' i ≠ 0 := fun e => h0' ((mem_subseqSums_iff a' 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using e⟩)
    have hbd_i := hB'_bd i
    have hneg1 : ((((5 : ZMod 6), (5 : ZMod 6)) +ᵥ B') \ B').card =
        ((((1 : ZMod 6), (1 : ZMod 6)) +ᵥ B') \ B').card := by
      have : ((5 : ZMod 6), (5 : ZMod 6)) = -((1 : ZMod 6), (1 : ZMod 6)) := by decide
      rw [this, card_vadd_sdiff_neg_eq, neg_neg]
    have hneg2 : ((((5 : ZMod 6), (1 : ZMod 6)) +ᵥ B') \ B').card =
        ((((1 : ZMod 6), (5 : ZMod 6)) +ᵥ B') \ B').card := by
      have : ((5 : ZMod 6), (1 : ZMod 6)) = -((1 : ZMod 6), (5 : ZMod 6)) := by decide
      rw [this, card_vadd_sdiff_neg_eq, neg_neg]
    rcases hu with hu0 | hu1 | hu5 <;> rcases hv with hv0 | hv1 | hv5
    · exact absurd (Prod.ext hu0 hv0 : a' i = 0) hnz
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hu0 hv1)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hu0 hv5)))
    · exact Or.inl (Prod.ext hu1 hv0)
    · exfalso; have : a' i = ((1 : ZMod 6), (1 : ZMod 6)) := Prod.ext hu1 hv1; rw [this] at hbd_i; omega
    · exfalso; have : a' i = ((1 : ZMod 6), (5 : ZMod 6)) := Prod.ext hu1 hv5; rw [this] at hbd_i; omega
    · exact Or.inr (Or.inl (Prod.ext hu5 hv0))
    · exfalso; have : a' i = ((5 : ZMod 6), (1 : ZMod 6)) := Prod.ext hu5 hv1; rw [this, hneg2] at hbd_i; omega
    · exfalso; have : a' i = ((5 : ZMod 6), (5 : ZMod 6)) := Prod.ext hu5 hv5; rw [this, hneg1] at hbd_i; omega
  -- Zero-freeness rules out opposite signs; ¬ Bad3 forces exactly 4 horizontal and 4 vertical!
  let Sx := Finset.univ.filter fun i : Fin 8 => (a' i).2 = 0
  let Sy := Finset.univ.filter fun i : Fin 8 => (a' i).1 = 0
  have hdisj_xy : Disjoint Sx Sy := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2
    exact h0' ((mem_subseqSums_iff a' 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using Prod.ext e2 e1⟩)
  have hunion_xy : Sx ∪ Sy = Finset.univ := by
    ext i; simp only [mem_union, Sx, Sy, mem_filter, mem_univ, true_and, iff_true]
    rcases ha'_axes i with h | h | h | h <;> simp [h]
  have hsum_xy : Sx.card + Sy.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisj_xy, hunion_xy]; decide
  have hSx_ge4 : 4 ≤ Sx.card := by
    by_contra hlt
    apply hnotbad3
    refine ⟨AddSubgroup.zmultiples y₀, isAddCyclic_zmultiples_aux y₀, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : (Finset.univ.filter fun i : Fin 8 => a i ∉ AddSubgroup.zmultiples y₀) ⊆ Sx := by
      intro i hi
      have hnot := (mem_filter.mp hi).2
      have hmem : i ∈ Sx ∪ Sy := hunion_xy ▸ mem_univ i
      rcases mem_union.mp hmem with hx | hy
      · exact hx
      · exfalso; apply hnot
        have h10 : (a' i).1 = 0 := (mem_filter.mp hy).2
        have haeq : a i = (a' i).2.val • y₀ := by
          have := ψ.apply_symm_apply (a i)
          change (a' i).1.val • x₀ + (a' i).2.val • y₀ = a i at this
          rw [h10, ZMod.val_zero, zero_smul, zero_add] at this; exact this.symm
        rw [haeq]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples y₀) _
    have := Finset.card_le_card hsub; omega
  have hSy_ge4 : 4 ≤ Sy.card := by
    by_contra hlt
    apply hnotbad3
    refine ⟨AddSubgroup.zmultiples x₀, isAddCyclic_zmultiples_aux x₀, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : (Finset.univ.filter fun i : Fin 8 => a i ∉ AddSubgroup.zmultiples x₀) ⊆ Sy := by
      intro i hi
      have hnot := (mem_filter.mp hi).2
      have hmem : i ∈ Sx ∪ Sy := hunion_xy ▸ mem_univ i
      rcases mem_union.mp hmem with hx | hy
      · exfalso; apply hnot
        have h20 : (a' i).2 = 0 := (mem_filter.mp hx).2
        have haeq : a i = (a' i).1.val • x₀ := by
          have := ψ.apply_symm_apply (a i)
          change (a' i).1.val • x₀ + (a' i).2.val • y₀ = a i at this
          rw [h20, ZMod.val_zero, zero_smul, add_zero] at this; exact this.symm
        rw [haeq]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x₀) _
      · exact hy
    have := Finset.card_le_card hsub; omega
  have hSx4 : Sx.card = 4 := by omega
  have hSy4 : Sy.card = 4 := by omega
  -- All elements of Sx are equal (either all (1,0) or all (5,0)), and all of Sy are equal!
  have hSx_const : ∃ sx : ZMod 6, (sx = 1 ∨ sx = 5) ∧ ∀ i ∈ Sx, a' i = (sx, 0) := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Sx.card)
    have hi₀_2 : (a' i₀).2 = 0 := (mem_filter.mp hi₀).2
    have hi₀_1 : (a' i₀).1 = 1 ∨ (a' i₀).1 = 5 := by
      rcases ha'_axes i₀ with h | h | h | h
      · left; exact congrArg Prod.fst h
      · right; exact congrArg Prod.fst h
      · exfalso; exact (by decide : (1 : ZMod 6) ≠ 0) ((congrArg Prod.snd h).symm.trans hi₀_2)
      · exfalso; exact (by decide : (5 : ZMod 6) ≠ 0) ((congrArg Prod.snd h).symm.trans hi₀_2)
    refine ⟨(a' i₀).1, hi₀_1, fun i hi => ?_⟩
    have hi_2 : (a' i).2 = 0 := (mem_filter.mp hi).2
    have hi_1 : (a' i).1 = 1 ∨ (a' i).1 = 5 := by
      rcases ha'_axes i with h | h | h | h
      · left; exact congrArg Prod.fst h
      · right; exact congrArg Prod.fst h
      · exfalso; exact (by decide : (1 : ZMod 6) ≠ 0) ((congrArg Prod.snd h).symm.trans hi_2)
      · exfalso; exact (by decide : (5 : ZMod 6) ≠ 0) ((congrArg Prod.snd h).symm.trans hi_2)
    by_cases heq : (a' i).1 = (a' i₀).1
    · exact Prod.ext heq hi_2
    · exfalso
      have hne : i ≠ i₀ := fun e => heq (e ▸ rfl)
      apply h0'
      refine (mem_subseqSums_iff a' 0).mpr ⟨{i, i₀}, ⟨i, by simp⟩, ?_⟩
      rw [Finset.sum_pair hne]
      have hsum1 : (a' i).1 + (a' i₀).1 = 0 := by
        rcases hi_1 with h1 | h1 <;> rcases hi₀_1 with h2 | h2
        · exact absurd (h1.trans h2.symm) heq
        · rw [h1, h2]; decide
        · rw [h1, h2]; decide
        · exact absurd (h1.trans h2.symm) heq
      exact Prod.ext hsum1 (by simp [hi_2, hi₀_2])
  have hSy_const : ∃ sy : ZMod 6, (sy = 1 ∨ sy = 5) ∧ ∀ i ∈ Sy, a' i = (0, sy) := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Sy.card)
    have hi₀_1 : (a' i₀).1 = 0 := (mem_filter.mp hi₀).2
    have hi₀_2 : (a' i₀).2 = 1 ∨ (a' i₀).2 = 5 := by
      rcases ha'_axes i₀ with h | h | h | h
      · exfalso; exact (by decide : (1 : ZMod 6) ≠ 0) ((congrArg Prod.fst h).symm.trans hi₀_1)
      · exfalso; exact (by decide : (5 : ZMod 6) ≠ 0) ((congrArg Prod.fst h).symm.trans hi₀_1)
      · left; exact congrArg Prod.snd h
      · right; exact congrArg Prod.snd h
    refine ⟨(a' i₀).2, hi₀_2, fun i hi => ?_⟩
    have hi_1 : (a' i).1 = 0 := (mem_filter.mp hi).2
    have hi_2 : (a' i).2 = 1 ∨ (a' i).2 = 5 := by
      rcases ha'_axes i with h | h | h | h
      · exfalso; exact (by decide : (1 : ZMod 6) ≠ 0) ((congrArg Prod.fst h).symm.trans hi_1)
      · exfalso; exact (by decide : (5 : ZMod 6) ≠ 0) ((congrArg Prod.fst h).symm.trans hi_1)
      · left; exact congrArg Prod.snd h
      · right; exact congrArg Prod.snd h
    by_cases heq : (a' i).2 = (a' i₀).2
    · exact Prod.ext hi_1 heq
    · exfalso
      have hne : i ≠ i₀ := fun e => heq (e ▸ rfl)
      apply h0'
      refine (mem_subseqSums_iff a' 0).mpr ⟨{i, i₀}, ⟨i, by simp⟩, ?_⟩
      rw [Finset.sum_pair hne]
      have hsum2 : (a' i).2 + (a' i₀).2 = 0 := by
        rcases hi_2 with h1 | h1 <;> rcases hi₀_2 with h2 | h2
        · exact absurd (h1.trans h2.symm) heq
        · rw [h1, h2]; decide
        · rw [h1, h2]; decide
        · exact absurd (h1.trans h2.symm) heq
      exact Prod.ext (by simp [hi_1, hi₀_1]) hsum2
  rcases hSx_const with ⟨sx, hsx, hSxeq⟩
  rcases hSy_const with ⟨sy, hsy, hSyeq⟩
  -- Therefore subseqSums a' contains all 24 nonzero pairs (u * sx, v * sy) for u, v ∈ range 5!
  let T : Finset (ℕ × ℕ) := (Finset.range 5 ×ˢ Finset.range 5).erase (0, 0)
  let F : ℕ × ℕ → ZMod 6 × ZMod 6 := fun p => ((p.1 : ZMod 6) * sx, (p.2 : ZMod 6) * sy)
  have hF_sub : T.image F ⊆ subseqSums a' := by
    intro z hz
    rcases mem_image.mp hz with ⟨⟨u, v⟩, huv, rfl⟩
    have huv0 : (u, v) ≠ (0, 0) := Finset.ne_of_mem_erase huv
    have huvm := Finset.mem_product.mp (Finset.mem_of_mem_erase huv)
    have hu4 : u ≤ 4 := by have := mem_range.mp huvm.1; omega
    have hv4 : v ≤ 4 := by have := mem_range.mp huvm.2; omega
    obtain ⟨Ux, hUx_sub, hUx_card⟩ := Finset.exists_subset_card_eq (by omega : u ≤ Sx.card)
    obtain ⟨Uy, hUy_sub, hUy_card⟩ := Finset.exists_subset_card_eq (by omega : v ≤ Sy.card)
    have hdisjU : Disjoint Ux Uy := Disjoint.mono hUx_sub hUy_sub hdisj_xy
    have hUne : (Ux ∪ Uy).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_union_of_disjoint hdisjU, hUx_card, hUy_card]
      by_contra h0; exact huv0 (Prod.ext (by omega) (by omega)))
    refine (mem_subseqSums_iff a' _).mpr ⟨Ux ∪ Uy, hUne, ?_⟩
    rw [Finset.sum_union hdisjU]
    have hs1 : ∑ i ∈ Ux, a' i = ((u : ZMod 6) * sx, 0) := by
      rw [Finset.sum_congr rfl fun i hi => hSxeq i (hUx_sub hi), Finset.sum_const, hUx_card]
      ext <;> simp [nsmul_eq_mul]
    have hs2 : ∑ i ∈ Uy, a' i = (0, (v : ZMod 6) * sy) := by
      rw [Finset.sum_congr rfl fun i hi => hSyeq i (hUy_sub hi), Finset.sum_const, hUy_card]
      ext <;> simp [nsmul_eq_mul]
    rw [hs1, hs2]; ext <;> simp [F]
  have hF_inj : Set.InjOn F (T : Set (ℕ × ℕ)) := by
    rintro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
    have hm1 := Finset.mem_product.mp (Finset.mem_of_mem_erase h1)
    have hm2 := Finset.mem_product.mp (Finset.mem_of_mem_erase h2)
    have hu1 : u1 < 5 := mem_range.mp hm1.1; have hv1 : v1 < 5 := mem_range.mp hm1.2
    have hu2 : u2 < 5 := mem_range.mp hm2.1; have hv2 : v2 < 5 := mem_range.mp hm2.2
    have hfst : (u1 : ZMod 6) * sx = (u2 : ZMod 6) * sx := congrArg Prod.fst heq
    have hsnd : (v1 : ZMod 6) * sy = (v2 : ZMod 6) * sy := congrArg Prod.snd heq
    have hcancel : ∀ (c : ZMod 6), (c = 1 ∨ c = 5) → ∀ a b : ℕ, a < 5 → b < 5 →
        (a : ZMod 6) * c = (b : ZMod 6) * c → a = b := by
      intro c hc a b ha hb hmul
      have hmul' : (a : ZMod 6) = (b : ZMod 6) := by
        rcases hc with rfl | rfl
        · simpa using hmul
        · have := congrArg (· * (5 : ZMod 6)) hmul
          have h55 : (5 : ZMod 6) * 5 = 1 := by decide
          simpa [mul_assoc, h55] using this
      have hv := congrArg ZMod.val hmul'
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact hv
    exact Prod.ext (hcancel sx hsx u1 u2 hu1 hu2 hfst) (hcancel sy hsy v1 v2 hv1 hv2 hsnd)
  have hcard24 : 24 ≤ (subseqSums a').card := by
    have hT24 : T.card = 24 := by decide
    calc 24 = T.card := hT24.symm
      _ = (T.image F).card := (Finset.card_image_of_injOn hF_inj).symm
      _ ≤ (subseqSums a').card := Finset.card_le_card hF_sub
  change 24 ≤ (subseqSums (ψ.symm ∘ a)).card at hcard24
  rw [card_subseqSums_comp_addEquiv ψ.symm a] at hcard24
  omega

/-! ### Section 10: Main Theorem 1.3 and H4 (t = 4) -/

/-- Theorem 1.3: Rank-2 with coExp >= 6, k >= 7, ¬ Bad3, ¬ Co2Bad1 -> |Σ(a)| >= 5k - 16. -/
theorem theorem_1_3 : ∀ k : ℕ, 7 ≤ k →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      HasRankLeTwo G → 6 ≤ coExp G →
      ∀ (a : Fin k → G), 0 ∉ subseqSums a → AddSubgroup.closure (Set.range a) = ⊤ →
        ¬ Bad3 a → ¬ Co2Bad1 a → 5 * k - 16 ≤ (subseqSums a).card := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk G _ _ _ hG hco a h0 hgen hnotbad3 hnotco2
    classical
    by_cases hk6 : k = 6
    · subst hk6
      have hnotbad2 : ¬ Bad2 a := fun ⟨K, hK, hle⟩ => hnotbad3 ⟨K, hK, by omega⟩
      have h12 := theorem_1_2 7 (by omega) G hG (by omega) a h0 hgen hnotbad2
      omega
    · have hk7 : 7 ≤ k := by omega
      -- Branch A: some element has order 2
      by_cases hex2 : ∃ i : Fin (k + 1), addOrderOf (a i) = 2
      · rcases hex2 with ⟨i, hord⟩
        let K := AddSubgroup.zmultiples (a i)
        obtain ⟨h0_bar, hgen_bar, hcard_bar⟩ := order_two_quotient_bound a i h0 hgen hord
        have hco_bar : 3 ≤ coExp (G ⧸ K) := coExp_quot_order_two_ge_three hG hco (a i) hord
        have hnotbad1_bar : ¬ Bad1 (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove) := by
          rintro ⟨Lbar, hLbar_cyc, hLbar_le1⟩
          apply hnotco2
          let L := Lbar.comap (QuotientAddGroup.mk' K)
          refine ⟨L, coExp_comap_order_two_le_two hG (a i) hord Lbar hLbar_cyc, ?_⟩
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hLbar_le1 ⊢
          have hsub : (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ L) ⊆
              (Finset.univ.filter fun m : Fin k => QuotientAddGroup.mk' K (a (i.succAbove m)) ∉ Lbar).image i.succAbove := by
            intro j hj
            have hjn : a j ∉ L := (mem_filter.mp hj).2
            have hji : j ≠ i := fun e => hjn (by
              change QuotientAddGroup.mk' K (a j) ∈ Lbar
              have hq0 : QuotientAddGroup.mk' K (a i) = 0 :=
                (QuotientAddGroup.eq_zero_iff (a i)).mpr (AddSubgroup.mem_zmultiples (a i))
              rw [e, hq0]
              exact Lbar.zero_mem)
            obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
            exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, hjn⟩, rfl⟩
          exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hLbar_le1
        have h11 := theorem_1_1 k (by omega) (G ⧸ K) (hasRankLeTwo_quotient hG K) hco_bar
          (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove) h0_bar hgen_bar hnotbad1_bar
        change 2 * (subseqSums (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove)).card + 1 ≤ (subseqSums a).card at hcard_bar
        omega
      · push Not at hex2
        -- Branch B: removing some a i drops coExp below 6
        by_cases hex_small : ∃ i : Fin (k + 1),
            coExp (AddSubgroup.closure (Set.range (a ∘ i.succAbove))) < 6
        · rcases hex_small with ⟨i, hi_lt⟩
          let a' := a ∘ i.succAbove
          let H' := AddSubgroup.closure (Set.range a')
          change coExp H' < 6 at hi_lt
          have hH'_rk := hasRankLeTwo_subgroup hG H'
          by_cases hd2 : coExp H' ≤ 2
          · exfalso; apply hnotco2
            refine ⟨H', by rw [coExp_congr_fintype (Fintype.ofFinite _) _]; exact hd2, ?_⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            have hsub : (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ H') ⊆ {i} := by
              intro j hj; have hjn := (mem_filter.mp hj).2
              by_contra hji; have hji' : j ≠ i := by simpa using hji
              obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji'
              exact hjn (AddSubgroup.subset_closure ⟨m, rfl⟩)
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hco3 : 3 ≤ coExp H' := by omega
            have hnot : a i ∉ H' := by
              intro hmem
              have htop : H' = ⊤ := by
                rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
                rintro _ ⟨j, rfl⟩
                by_cases hji : j = i
                · exact hji ▸ hmem
                · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                  exact AddSubgroup.subset_closure ⟨m, rfl⟩
              have heqv : H' ≃+ G := (AddEquiv.subsemigroupCongr (by rw [htop])).trans AddSubgroup.topEquiv
              have hco_eq : coExp H' = coExp G := by
                simp only [coExp, Fintype.card_congr heqv.toEquiv, addEquiv_exponent_eq heqv]
              omega
            let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
            have h0' : 0 ∉ subseqSums a' := by
              intro hm; apply h0
              rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
              refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
              rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
            have h0H : 0 ∉ subseqSums aH := by
              intro hm; apply h0'
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
              exact mem_image.mpr ⟨0, hm, rfl⟩
            have hnotbad1H : ¬ Bad1 aH := by
              rintro ⟨K, hK_cyc, hK_le1⟩
              apply hnotbad3
              let KG : AddSubgroup G := K.map H'.subtype
              have hKG_cyc : IsAddCyclic KG := by
                obtain ⟨⟨x, hx⟩, hgenK⟩ := hK_cyc
                refine ⟨⟨x.1, ⟨x, hx, rfl⟩⟩, fun y => ?_⟩
                rcases y with ⟨_, ⟨z, hz, rfl⟩⟩
                obtain ⟨m, hm⟩ := hgenK ⟨z, hz⟩
                exact ⟨m, Subtype.ext (congrArg (fun w : K => w.1.1) hm)⟩
              refine ⟨KG, hKG_cyc, ?_⟩
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le1 ⊢
              have hsub : (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ KG) ⊆
                  insert i ((Finset.univ.filter fun m : Fin k => aH m ∉ K).image i.succAbove) := by
                intro j hj
                by_cases hji : j = i
                · subst hji; exact mem_insert_self _ _
                · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                  refine mem_insert_of_mem (mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, fun hmK => ?_⟩, rfl⟩)
                  exact (mem_filter.mp hj).2 ⟨aH m, hmK, rfl⟩
              have h1 := ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
                (Nat.add_le_add_right (Finset.card_image_le.trans hK_le1) 1)
              omega
            have h11 := theorem_1_1 k (by omega) H' hH'_rk hco3 aH h0H (closure_range_restrict a') hnotbad1H
            have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                  Finset.card_image_of_injective _ Subtype.val_injective]
            have h1 := card_subseqSums_ge_of_notMem_closure a i h0 hnot
            change 2 * (subseqSums a').card + 1 ≤ (subseqSums a).card at h1
            omega
        · push Not at hex_small
          -- Branch C: removing some a i gives Co2Bad1
          by_cases hex_co2 : ∃ i : Fin (k + 1), Co2Bad1 (a ∘ i.succAbove)
          · rcases hex_co2 with ⟨i, L, hLco, hL_le1⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hL_le1
            let S_in := Finset.univ.filter fun j : Fin (k + 1) => a j ∈ L
            let S_out := Finset.univ.filter fun j : Fin (k + 1) => a j ∉ L
            have hSout_ge2 : 2 ≤ S_out.card := by
              by_contra hlt; apply hnotco2
              refine ⟨L, hLco, ?_⟩
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              change S_out.card ≤ 1; omega
            have hSout_le2 : S_out.card ≤ 2 := by
              have hsub : S_out.erase i ⊆ (Finset.univ.filter fun m : Fin k => a (i.succAbove m) ∉ L).image i.succAbove := by
                intro j hj; rcases mem_erase.mp hj with ⟨hji, hjout⟩
                obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hjout).2⟩, rfl⟩
              have h1 := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hL_le1
              have h2 := Finset.pred_card_le_card_erase (s := S_out) (a := i)
              omega
            have hSout_eq2 : S_out.card = 2 := by omega
            have hSin_eq : S_in.card = k - 1 := by
              have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
                (p := fun j => a j ∈ L)
              rw [Finset.card_univ, Fintype.card_fin] at hpart
              change S_in.card + S_out.card = k + 1 at hpart; omega
            obtain ⟨j₁, j₂, hj12, hSout_pair⟩ := Finset.card_eq_two.mp hSout_eq2
            let π : G →+ G ⧸ L := QuotientAddGroup.mk' L
            have hQ_ge3 : 3 ≤ Fintype.card (G ⧸ L) :=
              card_quotient_ge_three_of_coExp_le_two hG hco L (by rw [coExp_congr_fintype _ (Fintype.ofFinite _)]; exact hLco)
            have hj1_nz : π (a j₁) ≠ 0 := fun hz =>
              (mem_filter.mp (hSout_pair ▸ by simp : j₁ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hj2_nz : π (a j₂) ≠ 0 := fun hz =>
              (mem_filter.mp (hSout_pair ▸ by simp : j₂ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hQ_gen : AddSubgroup.closure ({π (a j₁), π (a j₂)} : Set (G ⧸ L)) = ⊤ := by
              rw [eq_top_iff]; intro q _
              obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L q
              have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
              have hmap : (AddSubgroup.closure (Set.range a)).map π ≤
                  AddSubgroup.closure ({π (a j₁), π (a j₂)} : Set (G ⧸ L)) := by
                rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
                rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
                by_cases hjL : a j ∈ L
                · have hq0 : π (a j) = 0 := (QuotientAddGroup.eq_zero_iff (a j)).mpr hjL
                  rw [hq0]; exact AddSubgroup.zero_mem _
                · have hjout : j ∈ S_out := mem_filter.mpr ⟨mem_univ _, hjL⟩
                  rw [hSout_pair] at hjout; simp only [mem_insert, mem_singleton] at hjout
                  rcases hjout with rfl | rfl <;> exact AddSubgroup.subset_closure (by simp)
              exact hmap ⟨x, hx, rfl⟩
            have hR_ge3 : 3 ≤ (insert 0 (subseqSumsOn S_out (π ∘ a))).card := by
              have hsub4 : ({0, π (a j₁), π (a j₂), π (a j₁) + π (a j₂)} : Finset (G ⧸ L)) ⊆
                  insert 0 (subseqSumsOn S_out (π ∘ a)) := by
                intro q hq; simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr ⟨{j₁}, by rw [hSout_pair]; simp, ⟨j₁, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr ⟨{j₂}, by rw [hSout_pair]; simp, ⟨j₂, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁, j₂}, by rw [hSout_pair], ⟨j₁, by simp⟩, by simp [Finset.sum_pair hj12]⟩)
              exact (coset_sum_two_ge_three hQ_ge3 (π (a j₁)) (π (a j₂)) hj1_nz hj2_nz hQ_gen).trans (Finset.card_le_card hsub4)
            -- Show |subseqSumsOn S_in a| >= 2 * (k - 1) - 1 using theorem_B on ⟨a_in⟩ (coExp >= 2 since ¬ Bad3 a)!
            let eIn : Fin (k - 1) ≃ {j : Fin (k + 1) // j ∈ S_in} :=
              (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSin_eq])).symm
            let aIn : Fin (k - 1) → G := fun m => a (eIn m).1
            let HIn := AddSubgroup.closure (Set.range aIn)
            let aInH : Fin (k - 1) → HIn := fun m => ⟨aIn m, AddSubgroup.subset_closure ⟨m, rfl⟩⟩
            have hIn_eq : subseqSums aIn = subseqSumsOn S_in a := by
              ext x; rw [mem_subseqSums_iff, mem_subseqSumsOn_iff]
              constructor
              · rintro ⟨I, hIne, rfl⟩
                refine ⟨I.image (fun m => (eIn m).1), ?_, hIne.image _, ?_⟩
                · intro j hj; rcases mem_image.mp hj with ⟨m, _, rfl⟩; exact (eIn m).2
                · rw [Finset.sum_image (fun _ _ _ _ h => eIn.injective (Subtype.ext h))]
              · rintro ⟨J, hJsub, hJne, rfl⟩
                let I : Finset (Fin (k - 1)) := Finset.univ.filter fun m => (eIn m).1 ∈ J
                have hIimg : I.image (fun m => (eIn m).1) = J := by
                  ext j; simp only [mem_image, I, mem_filter, mem_univ, true_and]
                  constructor
                  · rintro ⟨m, hm, rfl⟩; exact hm
                  · intro hj; exact ⟨eIn.symm ⟨j, hJsub hj⟩, by simpa using hj, by simp⟩
                have hIne : I.Nonempty := by
                  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  rw [hemp, Finset.image_empty] at hIimg; exact hJne.ne_empty hIimg.symm
                refine ⟨I, hIne, ?_⟩
                rw [← hIimg, Finset.sum_image (fun _ _ _ _ h => eIn.injective (Subtype.ext h))]
            have h0In : 0 ∉ subseqSums aIn := fun hm => h0 (subseqSumsOn_mono (Finset.subset_univ S_in) a (hIn_eq ▸ hm))
            have h0InH : 0 ∉ subseqSums aInH := fun hm => h0In (by
              rw [← subseqSums_restrict HIn aIn (fun m => AddSubgroup.subset_closure ⟨m, rfl⟩)]
              exact mem_image.mpr ⟨0, hm, rfl⟩)
            have hHIn_rk := hasRankLeTwo_subgroup hG HIn
            have hHIn_co2 : 2 ≤ coExp HIn := by
              obtain ⟨hdIn, _, _, _, _⟩ := rankLeTwo_params hHIn_rk
              by_contra hlt
              have hd1 : coExp HIn = 1 := by omega
              apply hnotbad3
              refine ⟨HIn, isAddCyclic_of_coExp_eq_one hHIn_rk hd1, ?_⟩
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              have hsub : (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ HIn) ⊆ S_out := by
                intro j hj; by_contra hnot
                have hjIn : j ∈ S_in := by
                  simp only [S_out, mem_filter, mem_univ, true_and, not_not] at hnot
                  exact mem_filter.mpr ⟨mem_univ _, hnot⟩
                apply (mem_filter.mp hj).2
                have : a j = aIn (eIn.symm ⟨j, hjIn⟩) := by simp [aIn]
                rw [this]; exact AddSubgroup.subset_closure ⟨_, rfl⟩
              exact (Finset.card_le_card hsub).trans (by omega)
            have hB := theorem_B (k - 1) (by omega) HIn hHIn_rk hHIn_co2 aInH h0InH (closure_range_restrict aIn)
            have hcardIn : (subseqSums aInH).card = (subseqSumsOn S_in a).card := by
              rw [← hIn_eq, ← subseqSums_restrict HIn aIn (fun m => AddSubgroup.subset_closure ⟨m, rfl⟩),
                  Finset.card_image_of_injective _ Subtype.val_injective]
            have h0_in : 0 ∉ subseqSumsOn S_in a := hIn_eq ▸ h0In
            have hins : (insert 0 (subseqSumsOn S_in a)).card = (subseqSumsOn S_in a).card + 1 :=
              Finset.card_insert_of_notMem h0_in
            have hsplit := card_subseqSums_ge_of_coset_split_strong a h0 L
            dsimp only at hsplit
            change (insert 0 (subseqSumsOn S_out (π ∘ a))).card *
                (insert 0 (subseqSumsOn S_in a)).card - 1 ≤ (subseqSums a).card at hsplit
            have hmul : 3 * (2 * k - 2) ≤ (insert 0 (subseqSumsOn S_out (π ∘ a))).card *
                (insert 0 (subseqSumsOn S_in a)).card :=
              Nat.mul_le_mul hR_ge3 (by omega)
            omega
          · push Not at hex_co2
            -- Branch D: removing some a i gives Bad3
            by_cases hex_bad3 : ∃ i : Fin (k + 1), Bad3 (a ∘ i.succAbove)
            · rcases hex_bad3 with ⟨i, K, hK_cyc, hK_le3⟩
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le3
              let S_in := Finset.univ.filter fun j : Fin (k + 1) => a j ∈ K
              let S_out := Finset.univ.filter fun j : Fin (k + 1) => a j ∉ K
              have hSout_ge4 : 4 ≤ S_out.card := by
                by_contra hlt; apply hnotbad3
                refine ⟨K, hK_cyc, ?_⟩
                rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
                change S_out.card ≤ 3; omega
              have hSout_le4 : S_out.card ≤ 4 := by
                have hsub : S_out.erase i ⊆ (Finset.univ.filter fun m : Fin k => a (i.succAbove m) ∉ K).image i.succAbove := by
                  intro j hj; rcases mem_erase.mp hj with ⟨hji, hjout⟩
                  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                  exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hjout).2⟩, rfl⟩
                have h1 := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hK_le3
                have h2 := Finset.pred_card_le_card_erase (s := S_out) (a := i)
                omega
              have hSout_eq4 : S_out.card = 4 := by omega
              have hSin_eq : S_in.card = k - 3 := by
                have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
                  (p := fun j => a j ∈ K)
                rw [Finset.card_univ, Fintype.card_fin] at hpart
                change S_in.card + S_out.card = k + 1 at hpart; omega
              -- Extract the 4 elements j1, j2, j3, j4 of S_out
              obtain ⟨j₁, hj1S, hcard3⟩ : ∃ j₁ ∈ S_out, (S_out.erase j₁).card = 3 := by
                obtain ⟨j₁, hj1⟩ := Finset.card_pos.mp (by omega : 0 < S_out.card)
                exact ⟨j₁, hj1, by rw [Finset.card_erase_of_mem hj1, hSout_eq4]⟩
              obtain ⟨j₂, j₃, j₄, hj23, hj24, hj34, her3⟩ := Finset.card_eq_three.mp hcard3
              have hSout_quad : S_out = {j₁, j₂, j₃, j₄} := by
                rw [← Finset.insert_erase hj1S, her3]
              have hj12 : j₁ ≠ j₂ := fun e => (Finset.notMem_erase j₁ S_out) (her3 ▸ (by simp [e]))
              have hj13 : j₁ ≠ j₃ := fun e => (Finset.notMem_erase j₁ S_out) (her3 ▸ (by simp [e]))
              have hj14 : j₁ ≠ j₄ := fun e => (Finset.notMem_erase j₁ S_out) (her3 ▸ (by simp [e]))
              let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
              have hQ_ge6 : 6 ≤ Fintype.card (G ⧸ K) := hco.trans (coExp_le_card_quotient_of_cyclic hG K hK_cyc)
              have hq1_nz : π (a j₁) ≠ 0 := fun hz =>
                (mem_filter.mp (hSout_quad ▸ by simp : j₁ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
              have hq2_nz : π (a j₂) ≠ 0 := fun hz =>
                (mem_filter.mp (hSout_quad ▸ by simp : j₂ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
              have hq3_nz : π (a j₃) ≠ 0 := fun hz =>
                (mem_filter.mp (hSout_quad ▸ by simp : j₃ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
              have hq4_nz : π (a j₄) ≠ 0 := fun hz =>
                (mem_filter.mp (hSout_quad ▸ by simp : j₄ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
              have hQ_gen : AddSubgroup.closure ({π (a j₁), π (a j₂), π (a j₃), π (a j₄)} : Set (G ⧸ K)) = ⊤ := by
                rw [eq_top_iff]; intro q _
                obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
                have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                have hmap : (AddSubgroup.closure (Set.range a)).map π ≤
                    AddSubgroup.closure ({π (a j₁), π (a j₂), π (a j₃), π (a j₄)} : Set (G ⧸ K)) := by
                  rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
                  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
                  by_cases hjK : a j ∈ K
                  · have hq0 : π (a j) = 0 := (QuotientAddGroup.eq_zero_iff (a j)).mpr hjK
                    rw [hq0]; exact AddSubgroup.zero_mem _
                  · have hjout : j ∈ S_out := mem_filter.mpr ⟨mem_univ _, hjK⟩
                    rw [hSout_quad] at hjout; simp only [mem_insert, mem_singleton] at hjout
                    rcases hjout with rfl | rfl | rfl | rfl <;> exact AddSubgroup.subset_closure (by simp)
                exact hmap ⟨x, hx, rfl⟩
              rcases coset_sum_four_ge_five hQ_ge6 (π (a j₁)) (π (a j₂)) (π (a j₃)) (π (a j₄))
                  hq1_nz hq2_nz hq3_nz hq4_nz hQ_gen with hR5 | ⟨Hbar, hHbar2, h3in⟩
              · -- |R| >= 5 -> |subseqSums a| >= 5 * (k - 2) - 1 = 5k - 11!
                have hsub16 : (({0, π (a j₁)} : Finset (G ⧸ K)) + {0, π (a j₂)} + {0, π (a j₃)} + {0, π (a j₄)}) ⊆
                    insert 0 (subseqSumsOn S_out (π ∘ a)) := by
                  intro q hq
                  rcases Finset.mem_add.mp hq with ⟨q123, hq123, q4, hq4, rfl⟩
                  rcases Finset.mem_add.mp hq123 with ⟨q12, hq12, q3, hq3, rfl⟩
                  rcases Finset.mem_add.mp hq12 with ⟨q1, hq1, q2, hq2, rfl⟩
                  simp only [mem_insert, mem_singleton] at hq1 hq2 hq3 hq4
                  let I1 : Finset (Fin (k + 1)) := if q1 = 0 then ∅ else {j₁}
                  let I2 : Finset (Fin (k + 1)) := if q2 = 0 then ∅ else {j₂}
                  let I3 : Finset (Fin (k + 1)) := if q3 = 0 then ∅ else {j₃}
                  let I4 : Finset (Fin (k + 1)) := if q4 = 0 then ∅ else {j₄}
                  let I := I1 ∪ I2 ∪ I3 ∪ I4
                  have hIsub : I ⊆ S_out := by
                    rw [hSout_quad]; intro j hj
                    simp only [I, I1, I2, I3, I4, mem_union] at hj
                    rcases hj with ((hj | hj) | hj) | hj
                    · split_ifs at hj
                      · exact absurd hj (Finset.notMem_empty _)
                      · rw [mem_singleton.mp hj]; simp
                    · split_ifs at hj
                      · exact absurd hj (Finset.notMem_empty _)
                      · rw [mem_singleton.mp hj]; simp
                    · split_ifs at hj
                      · exact absurd hj (Finset.notMem_empty _)
                      · rw [mem_singleton.mp hj]; simp
                    · split_ifs at hj
                      · exact absurd hj (Finset.notMem_empty _)
                      · rw [mem_singleton.mp hj]; simp
                  have hIsum : ∑ j ∈ I, (π ∘ a) j = q1 + q2 + q3 + q4 := by
                    have hd12 : Disjoint I1 I2 := by
                      dsimp only [I1, I2]; split_ifs <;>
                        simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
                          Finset.disjoint_singleton, ne_eq, hj12, not_false_eq_true]
                    have hd123 : Disjoint (I1 ∪ I2) I3 := by
                      dsimp only [I1, I2, I3]; rw [Finset.disjoint_union_left]; split_ifs <;>
                        simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
                          Finset.disjoint_singleton, ne_eq, hj13, hj23, not_false_eq_true, and_self]
                    have hd1234 : Disjoint (I1 ∪ I2 ∪ I3) I4 := by
                      dsimp only [I1, I2, I3, I4]; rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
                      split_ifs <;>
                        simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
                          Finset.disjoint_singleton, ne_eq, hj14, hj24, hj34, not_false_eq_true, and_self]
                    rw [Finset.sum_union hd1234, Finset.sum_union hd123, Finset.sum_union hd12]
                    have hs1 : ∑ j ∈ I1, (π ∘ a) j = q1 := by
                      rcases hq1 with rfl | rfl
                      · simp only [I1, ↓reduceIte, Finset.sum_empty]
                      · simp only [I1, hq1_nz, ↓reduceIte, Finset.sum_singleton, Function.comp_apply]
                    have hs2 : ∑ j ∈ I2, (π ∘ a) j = q2 := by
                      rcases hq2 with rfl | rfl
                      · simp only [I2, ↓reduceIte, Finset.sum_empty]
                      · simp only [I2, hq2_nz, ↓reduceIte, Finset.sum_singleton, Function.comp_apply]
                    have hs3 : ∑ j ∈ I3, (π ∘ a) j = q3 := by
                      rcases hq3 with rfl | rfl
                      · simp only [I3, ↓reduceIte, Finset.sum_empty]
                      · simp only [I3, hq3_nz, ↓reduceIte, Finset.sum_singleton, Function.comp_apply]
                    have hs4 : ∑ j ∈ I4, (π ∘ a) j = q4 := by
                      rcases hq4 with rfl | rfl
                      · simp only [I4, ↓reduceIte, Finset.sum_empty]
                      · simp only [I4, hq4_nz, ↓reduceIte, Finset.sum_singleton, Function.comp_apply]
                    rw [hs1, hs2, hs3, hs4]
                  by_cases hIne : I.Nonempty
                  · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr ⟨I, hIsub, hIne, hIsum⟩)
                  · rw [Finset.not_nonempty_iff_eq_empty] at hIne
                    rw [hIne, Finset.sum_empty] at hIsum
                    rw [← hIsum]; exact mem_insert_self _ _
                have hR_ge5 : 5 ≤ (insert 0 (subseqSumsOn S_out (π ∘ a))).card := hR5.trans (Finset.card_le_card hsub16)
                have h0_in : 0 ∉ subseqSumsOn S_in a := fun h => h0 (subseqSumsOn_mono (Finset.subset_univ S_in) a h)
                have hin_ge := card_subseqSumsOn_ge_card S_in a h0_in
                have hins : (insert 0 (subseqSumsOn S_in a)).card = (subseqSumsOn S_in a).card + 1 :=
                  Finset.card_insert_of_notMem h0_in
                have hsplit := card_subseqSums_ge_of_coset_split_strong a h0 K
                dsimp only at hsplit
                change (insert 0 (subseqSumsOn S_out (π ∘ a))).card *
                    (insert 0 (subseqSumsOn S_in a)).card - 1 ≤ (subseqSums a).card at hsplit
                have hmul : 5 * (k - 2) ≤ (insert 0 (subseqSumsOn S_out (π ∘ a))).card *
                    (insert 0 (subseqSumsOn S_in a)).card :=
                  Nat.mul_le_mul hR_ge5 (by omega)
                omega
              · -- 3 of q₁..q₄ lie in order-2 subgroup Hbar <= G / K -> L = Hbar.comap π has coExp L <= 2 and <= 1 outside L!
                exfalso; apply hnotco2
                let L : AddSubgroup G := Hbar.comap π
                have hHbar2_ft : Fintype.card Hbar = 2 := by rw [← Nat.card_eq_fintype_card]; exact hHbar2
                have hLco2 : coExp L ≤ 2 := by
                  have hL_rk := hasRankLeTwo_subgroup hG L
                  obtain ⟨_, heL, _, hcardL, _⟩ := rankLeTwo_params hL_rk
                  let φ : L →+ Hbar :=
                    { toFun := fun x => ⟨π x.1, x.2⟩
                      map_zero' := by ext; exact map_zero π
                      map_add' := fun x y => by ext; exact map_add π x.1 y.1 }
                  have hφ_surj : Function.Surjective φ := by
                    rintro ⟨q, hq⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q; exact ⟨⟨x, hq⟩, rfl⟩
                  have hker_eq : Fintype.card φ.ker = Fintype.card K := by
                    refine Fintype.card_congr
                      { toFun := fun x => ⟨x.1.1, (QuotientAddGroup.eq_zero_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
                        invFun := fun y => ⟨⟨y.1, by
                            change π y.1 ∈ Hbar
                            have hq0 : π y.1 = 0 := (QuotientAddGroup.eq_zero_iff y.1).mpr y.2
                            rw [hq0]; exact Hbar.zero_mem⟩,
                          by ext; exact (QuotientAddGroup.eq_zero_iff y.1).mpr y.2⟩
                        left_inv := fun _ => by ext; rfl
                        right_inv := fun _ => by ext; rfl }
                  have hL_eq : Fintype.card L = 2 * Fintype.card K := by
                    have hq := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
                    have hlag : Fintype.card L = Fintype.card (L ⧸ φ.ker) * Fintype.card φ.ker := by
                      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                      exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
                    rw [hlag, Fintype.card_congr hq.toEquiv, hHbar2_ft, hker_eq]
                  have hK_le : Fintype.card K ≤ AddMonoid.exponent L := by
                    have hKL : K ≤ L := fun x hx => by
                      change π x ∈ Hbar
                      have hq0 : π x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
                      rw [hq0]; exact Hbar.zero_mem
                    let KL : AddSubgroup L := K.comap L.subtype
                    have hKL_cyc : IsAddCyclic KL := by
                      obtain ⟨x, hx⟩ := hK_cyc
                      refine ⟨⟨⟨x.1, hKL x.2⟩, x.2⟩, fun ⟨⟨y, hyL⟩, hyK⟩ => ?_⟩
                      obtain ⟨m, hm⟩ := hx ⟨y, hyK⟩
                      dsimp only at hm
                      refine ⟨m, Subtype.ext (Subtype.ext ?_)⟩
                      change m • x.1 = y
                      exact congrArg Subtype.val hm
                    have hKL_card : Fintype.card KL = Fintype.card K :=
                      Fintype.card_congr
                        { toFun := fun x => ⟨x.1.1, x.2⟩
                          invFun := fun y => ⟨⟨y.1, hKL y.2⟩, y.2⟩
                          left_inv := fun _ => by ext; rfl
                          right_inv := fun _ => by ext; rfl }
                    rw [← hKL_card]; exact card_cyclic_le_exponent hL_rk KL hKL_cyc
                  have : coExp L * AddMonoid.exponent L ≤ 2 * AddMonoid.exponent L := by
                    rw [← hcardL, hL_eq]; omega
                  nlinarith
                refine ⟨L, by rw [coExp_congr_fintype (Fintype.ofFinite _) _]; exact hLco2, ?_⟩
                rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
                have hout_sub : ∀ j_out : Fin (k + 1),
                    (∀ j ∈ S_out, j ≠ j_out → π (a j) ∈ Hbar) →
                    (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ L).card ≤ 1 := by
                  intro j_out hj_out
                  have hsub : (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ L) ⊆ {j_out} := by
                    intro j hj
                    have hjn : π (a j) ∉ Hbar := (mem_filter.mp hj).2
                    have hjS : j ∈ S_out := by
                      refine mem_filter.mpr ⟨mem_univ _, fun hjK => hjn ?_⟩
                      have hq0 : π (a j) = 0 := (QuotientAddGroup.eq_zero_iff (a j)).mpr hjK
                      rw [hq0]; exact Hbar.zero_mem
                    by_contra hne; have hne' : j ≠ j_out := by simpa using hne
                    exact hjn (hj_out j hjS hne')
                  exact (Finset.card_le_card hsub).trans (by simp)
                rcases h3in with ⟨h1, h2, h3⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h2, h3, h4⟩
                · exact hout_sub j₄ fun j hj hne => by
                    rw [hSout_quad] at hj; simp only [mem_insert, mem_singleton] at hj
                    rcases hj with rfl | rfl | rfl | rfl <;> first | assumption | exact absurd rfl hne
                · exact hout_sub j₃ fun j hj hne => by
                    rw [hSout_quad] at hj; simp only [mem_insert, mem_singleton] at hj
                    rcases hj with rfl | rfl | rfl | rfl <;> first | assumption | exact absurd rfl hne
                · exact hout_sub j₂ fun j hj hne => by
                    rw [hSout_quad] at hj; simp only [mem_insert, mem_singleton] at hj
                    rcases hj with rfl | rfl | rfl | rfl <;> first | assumption | exact absurd rfl hne
                · exact hout_sub j₁ fun j hj hne => by
                    rw [hSout_quad] at hj; simp only [mem_insert, mem_singleton] at hj
                    rcases hj with rfl | rfl | rfl | rfl <;> first | assumption | exact absurd rfl hne
            · push Not at hex_bad3
              -- Branch E: Boundary case! Every deletion has |Σ(a ∘ i.succAbove)| >= 5k - 16
              by_contra hlt
              push Not at hlt
              let A := subseqSums a
              have hAlt : A.card ≤ 5 * k - 12 := by change A.card < 5 * (k + 1) - 16 at hlt; omega
              have hdrop : ∀ i : Fin (k + 1), 5 * k - 16 ≤ (subseqSums (a ∘ i.succAbove)).card := by
                intro i
                let a' := a ∘ i.succAbove
                let H' := AddSubgroup.closure (Set.range a')
                let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
                have h0' : 0 ∉ subseqSums a' := by
                  intro hm; apply h0
                  rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
                  refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
                  rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
                have h0H : 0 ∉ subseqSums aH := by
                  intro hm; apply h0'
                  rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
                  exact mem_image.mpr ⟨0, hm, rfl⟩
                have hnotbad3H : ¬ Bad3 aH := by
                  rintro ⟨K, hK_cyc, hK_le3⟩
                  apply hex_bad3 i
                  let KG : AddSubgroup G := K.map H'.subtype
                  have hKG_cyc : IsAddCyclic KG := by
                    obtain ⟨⟨x, hx⟩, hgenK⟩ := hK_cyc
                    refine ⟨⟨x.1, ⟨x, hx, rfl⟩⟩, fun y => ?_⟩
                    rcases y with ⟨_, ⟨z, hz, rfl⟩⟩
                    obtain ⟨m, hm⟩ := hgenK ⟨z, hz⟩
                    exact ⟨m, Subtype.ext (congrArg (fun w : K => w.1.1) hm)⟩
                  refine ⟨KG, hKG_cyc, ?_⟩
                  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le3 ⊢
                  refine (Finset.card_le_card fun j hj => ?_).trans hK_le3
                  refine mem_filter.mpr ⟨mem_univ _, fun hm => (mem_filter.mp hj).2 ⟨aH j, hm, rfl⟩⟩
                have hnotco2H : ¬ Co2Bad1 aH := by
                  rintro ⟨L, hLco, hL_le1⟩
                  apply hex_co2 i
                  let LG : AddSubgroup G := L.map H'.subtype
                  have hLG_eqv : L ≃+ LG :=
                    { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
                      invFun := fun y => ⟨y.2.choose, y.2.choose_spec.1⟩
                      left_inv := fun x => Subtype.ext (Subtype.ext (by
                        have h := (⟨x.1, x.2, rfl⟩ : x.1.1 ∈ LG).choose_spec.2; exact h))
                      right_inv := fun y => Subtype.ext y.2.choose_spec.2
                      map_add' := fun _ _ => by ext; rfl }
                  have hLGco : coExp LG ≤ 2 := by
                    have hco_eq : coExp LG = @coExp L _ (Fintype.ofFinite _) := by
                      rw [coExp_congr_fintype _ (Fintype.ofFinite _)]
                      simp only [coExp]
                      rw [@Fintype.card_congr _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) hLG_eqv.symm.toEquiv,
                        addEquiv_exponent_eq hLG_eqv.symm]
                    omega
                  refine ⟨LG, by rw [coExp_congr_fintype (Fintype.ofFinite _) _]; exact hLGco, ?_⟩
                  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hL_le1 ⊢
                  refine (Finset.card_le_card fun j hj => ?_).trans hL_le1
                  refine mem_filter.mpr ⟨mem_univ _, fun hm => (mem_filter.mp hj).2 ⟨aH j, hm, rfl⟩⟩
                have hIH := ih hk7 H' (hasRankLeTwo_subgroup hG H') (hex_small i) aH h0H
                  (closure_range_restrict a') hnotbad3H hnotco2H
                have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
                  rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                      Finset.card_image_of_injective _ Subtype.val_injective]
                change 5 * k - 16 ≤ (subseqSums a').card
                omega
              let X : Finset G := Finset.univ.image a
              have hX0 : (0 : G) ∉ X := fun hm => by
                rcases mem_image.mp hm with ⟨i, _, hi⟩
                exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using hi⟩)
              have hXgen : AddSubgroup.closure (X : Set G) = ⊤ := by
                have : (X : Set G) = Set.range a := by ext x; simp [X]
                rw [this]; exact hgen
              have hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 4 := fun x hx => by
                rcases mem_image.mp hx with ⟨i, _, rfl⟩
                have h1 := card_vadd_sdiff_le_sub_succAbove a i
                have h2 := hdrop i
                change ((a i +ᵥ A) \ A).card ≤ A.card - (subseqSums (a ∘ i.succAbove)).card at h1
                omega
              have hA_ge20 : 20 ≤ A.card := by
                have hnotbad1 : ¬ Bad1 a := fun ⟨K, hK, hle⟩ => hnotbad3 ⟨K, hK, by omega⟩
                have h11 := theorem_1_1 (k + 1) (by omega) G hG (by omega) a h0 hgen hnotbad1
                change 3 * (k + 1) - 4 ≤ A.card at h11; omega
              obtain ⟨hd, he, hde, hcardG, ⟨eqv⟩⟩ := rankLeTwo_params hG
              have he_ge6 : 6 ≤ AddMonoid.exponent G := hco.trans (Nat.le_of_dvd (by omega) hde)
              -- Show (Finset.univ \ A).card <= 16 (and <= 13 if len = d + e - 3!)
              -- Split on whether ∃ i₀ with 5 <= addOrderOf (a i₀)
              have hcompl_le16 : (Finset.univ \ A).card ≤ 16 := by
                by_cases hex5 : ∃ i₀ : Fin (k + 1), 5 ≤ addOrderOf (a i₀)
                · rcases hex5 with ⟨i₀, hi₀_ord⟩
                  let Y : Finset G := {a i₀}
                  let H := AddSubgroup.closure (Y : Set G)
                  have hYX : Y ⊆ X := Finset.singleton_subset_iff.mpr (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩)
                  have hH_eq : H = AddSubgroup.zmultiples (a i₀) := by simp [H, Y, AddSubgroup.zmultiples_eq_closure]
                  have hH_cyc : IsAddCyclic H := by rw [hH_eq]; exact isAddCyclic_zmultiples_aux (a i₀)
                  have hH_card : 5 ≤ Fintype.card H := by
                    have : Fintype.card H = addOrderOf (a i₀) := by rw [← Nat.card_eq_fintype_card, hH_eq, Nat.card_zmultiples]
                    omega
                  have hQ_card : 5 ≤ Fintype.card (G ⧸ H) :=
                    (by omega : 5 ≤ coExp G).trans (coExp_le_card_quotient_of_cyclic hG H hH_cyc)
                  have h29 := min_card_le_sq 4 (by omega) X Y A hX0 hXgen hYX hXbd H rfl hH_card hQ_card
                  rcases min_le_iff.mp h29 with h1 | h2 <;> omega
                · push Not at hex5
                  -- Every a i has order 3 or 4, so e | 12 -> e = 12, and ∃ i₃ (ord 3), i₄ (ord 4)!
                  have h34 : ∀ i : Fin (k + 1), addOrderOf (a i) = 3 ∨ addOrderOf (a i) = 4 := fun i => by
                    have hnz : a i ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using h⟩)
                    have hge2 := addOrderOf_ge_two hnz; have hne2 := hex2 i; have hlt5 := hex5 i; omega
                  have he_dvd12 : AddMonoid.exponent G ∣ 12 := by
                    apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero; intro x
                    have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                    have hle : AddSubgroup.closure (Set.range a) ≤ (nsmulAddMonoidHom 12).ker := by
                      rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩
                      rcases h34 i with h3 | h4
                      · change 12 • a i = 0; rw [show (12 : ℕ) = 3 * 4 by rfl, mul_nsmul, ← h3, addOrderOf_nsmul_eq_zero, smul_zero]
                      · change 12 • a i = 0; rw [show (12 : ℕ) = 4 * 3 by rfl, mul_nsmul, ← h4, addOrderOf_nsmul_eq_zero, smul_zero]
                    exact hle hx
                  have he12 : AddMonoid.exponent G = 12 := by
                    have hle12 := Nat.le_of_dvd (by omega) he_dvd12
                    rcases he_dvd12 with ⟨q, hq⟩
                    by_cases hq1 : q = 1
                    · rw [hq1, mul_one] at hq; exact hq.symm
                    · have hq2 : 2 ≤ q := by
                        by_contra hlt; have : q = 0 := by omega
                        rw [this, mul_zero] at hq; omega
                      have : AddMonoid.exponent G ≤ 6 := by nlinarith only [hq, hq2, hle12]
                      have he6 : AddMonoid.exponent G = 6 := by omega
                      -- If exp = 6, no element has order 4 (4 ∤ 6), so all have order 3 -> exp | 3, impossible!
                      exfalso
                      have h3G : ∀ x : G, 3 • x = 0 := fun x => by
                        have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                        have hle : AddSubgroup.closure (Set.range a) ≤ (nsmulAddMonoidHom 3).ker := by
                          rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩
                          rcases h34 i with h3 | h4
                          · change 3 • a i = 0; rw [← h3]; exact addOrderOf_nsmul_eq_zero (a i)
                          · exfalso
                            have hdvd := addOrderOf_dvd_of_nsmul_eq_zero (AddMonoid.exponent_nsmul_eq_zero (a i))
                            rw [h4, he6] at hdvd; omega
                        exact hle hx
                      have hdvd3 := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h3G
                      have := Nat.le_of_dvd (by omega) hdvd3; omega
                  have hex3 : ∃ i₃ : Fin (k + 1), addOrderOf (a i₃) = 3 := by
                    by_contra hall; push Not at hall
                    have h4G : ∀ x : G, 4 • x = 0 := fun x => by
                      have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                      have hle : AddSubgroup.closure (Set.range a) ≤ (nsmulAddMonoidHom 4).ker := by
                        rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩
                        have h4 : addOrderOf (a i) = 4 := by rcases h34 i with h3 | h4; exact absurd h3 (hall i); exact h4
                        change 4 • a i = 0; rw [← h4]; exact addOrderOf_nsmul_eq_zero (a i)
                      exact hle hx
                    have := Nat.le_of_dvd (by omega) (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h4G); omega
                  have hex4 : ∃ i₄ : Fin (k + 1), addOrderOf (a i₄) = 4 := by
                    by_contra hall; push Not at hall
                    have h3G : ∀ x : G, 3 • x = 0 := fun x => by
                      have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                      have hle : AddSubgroup.closure (Set.range a) ≤ (nsmulAddMonoidHom 3).ker := by
                        rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩
                        have h3 : addOrderOf (a i) = 3 := by rcases h34 i with h3 | h4; exact h3; exact absurd h4 (hall i)
                        change 3 • a i = 0; rw [← h3]; exact addOrderOf_nsmul_eq_zero (a i)
                      exact hle hx
                    have := Nat.le_of_dvd (by omega) (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h3G); omega
                  rcases hex3 with ⟨i₃, hi3⟩; rcases hex4 with ⟨i₄, hi4⟩
                  let H := AddSubgroup.closure ({a i₃, a i₄} : Set G)
                  have hH_card12 : Fintype.card H = 12 := by
                    -- Show |H| = 12 (divisible by 3 and 4, and <= 12 since image of ZMod 3 x ZMod 4)
                    let φ : ZMod 3 × ZMod 4 → H := fun p =>
                      ⟨p.1.val • a i₃ + p.2.val • a i₄, H.add_mem
                        (H.nsmul_mem (AddSubgroup.subset_closure (by simp)) _)
                        (H.nsmul_mem (AddSubgroup.subset_closure (by simp)) _)⟩
                    have hH_le12 : Fintype.card H ≤ 12 := by
                      have hsurj : Function.Surjective φ := by
                        rintro ⟨x, hx⟩
                        have hle : H ≤ AddSubgroup.zmultiples (a i₃) ⊔ AddSubgroup.zmultiples (a i₄) := by
                          rw [AddSubgroup.closure_le]; intro w hw
                          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
                          rcases hw with rfl | rfl
                          · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
                          · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
                        rcases AddSubgroup.mem_sup.mp (hle hx) with ⟨y1, ⟨z1, rfl⟩, y2, ⟨z2, rfl⟩, rfl⟩
                        refine ⟨((z1 : ZMod 3), (z2 : ZMod 4)), Subtype.ext ?_⟩
                        have h1 : (z1 : ZMod 3).val • a i₃ = z1 • a i₃ :=
                          zsmul_eq_zmod_val_nsmul (a i₃) (hi3 ▸ addOrderOf_nsmul_eq_zero (a i₃)) z1
                        have h2 : (z2 : ZMod 4).val • a i₄ = z2 • a i₄ :=
                          zsmul_eq_zmod_val_nsmul (a i₄) (hi4 ▸ addOrderOf_nsmul_eq_zero (a i₄)) z2
                        exact congrArg₂ (· + ·) h1 h2
                      exact (Fintype.card_le_of_surjective φ hsurj).trans (by decide)
                    have hd3 : 3 ∣ Fintype.card H := by
                      have hord : addOrderOf (⟨a i₃, AddSubgroup.subset_closure (by simp)⟩ : H) = 3 := by
                        rw [← hi3]; exact (AddSubgroup.addOrderOf_coe _).symm
                      rw [← hord]; exact addOrderOf_dvd_card
                    have hd4 : 4 ∣ Fintype.card H := by
                      have hord : addOrderOf (⟨a i₄, AddSubgroup.subset_closure (by simp)⟩ : H) = 4 := by
                        rw [← hi4]; exact (AddSubgroup.addOrderOf_coe _).symm
                      rw [← hord]; exact addOrderOf_dvd_card
                    have hd12 : 12 ∣ Fintype.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd3 hd4
                    have hpos : 0 < Fintype.card H := Fintype.card_pos
                    exact le_antisymm hH_le12 (Nat.le_of_dvd hpos hd12)
                  have hQ_ge5 : 5 ≤ Fintype.card (G ⧸ H) := by
                    have hlag : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
                      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                      exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
                    rw [hcardG, he12, hH_card12] at hlag; omega
                  exact (zmod12_complement_le_12 X A (a i₃) (a i₄)
                    (mem_image.mpr ⟨i₃, mem_univ _, rfl⟩) (mem_image.mpr ⟨i₄, mem_univ _, rfl⟩)
                    hi3 hi4 hX0 hXgen hXbd (by omega) hQ_ge5).trans (by omega)
              have hcompl_add : (Finset.univ \ A).card + A.card = Fintype.card G := by
                have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
                rwa [Finset.card_univ] at this
              by_cases hc1 : (Finset.univ \ A).card ≤ 1
              · have hdav := davenport_rankLeTwo hG a h0
                have hmul : 5 * coExp G + 5 * AddMonoid.exponent G ≤
                    coExp G * AddMonoid.exponent G + 25 := by nlinarith only [hco, he_ge6]
                omega
              · have h0_in_c : (0 : G) ∈ Finset.univ \ A := mem_sdiff.mpr ⟨mem_univ _, h0⟩
                have hne_c : ((Finset.univ \ A).erase 0).Nonempty := by
                  apply Finset.card_pos.mp; rw [Finset.card_erase_of_mem h0_in_c]; omega
                rcases hne_c with ⟨y, hy⟩
                have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
                have hyA : y ∉ A := (mem_sdiff.mp (Finset.mem_of_mem_erase hy)).2
                have h0_snoc := zero_notMem_subseqSums_snoc a y h0 hy0 hyA
                have hdav := davenport_rankLeTwo hG (Fin.snoc (α := fun _ => G) a (-y)) h0_snoc
                -- Check if the generic bound d * e - 16 >= 5 * k - 11 already closes it!
                by_cases hgen_ok : 5 * k - 11 ≤ coExp G * AddMonoid.exponent G - 16
                · omega
                · -- Only 6 exceptional (d, e, k) triples exist!
                  have hd_le8 : coExp G ≤ 8 := by
                    by_contra hd9
                    have he9 : 9 ≤ AddMonoid.exponent G := (by omega : 9 ≤ coExp G).trans (Nat.le_of_dvd (by omega) hde)
                    have : 5 * coExp G + 5 * AddMonoid.exponent G ≤ coExp G * AddMonoid.exponent G + 15 := by
                      nlinarith only [hd9, he9]
                    omega
                  have hd_cases : coExp G = 6 ∨ coExp G = 7 ∨ coExp G = 8 := by omega
                  rcases hd_cases with hd6 | hd7 | hd8
                  · -- d = 6: e ∈ {6, 12} (since e >= 18 gives (6-5)(18-5) = 13 >= 10!)
                    rcases hde with ⟨q, hq⟩
                    have hq_le2 : q = 1 ∨ q = 2 := by
                      have : q ≠ 0 := by intro h0q; rw [h0q, mul_zero] at hq; omega
                      by_contra hge3
                      have hq3 : 3 ≤ q := by omega
                      have he18 : 18 ≤ AddMonoid.exponent G := by nlinarith only [hq, hq3, hd6]
                      have : 5 * coExp G + 5 * AddMonoid.exponent G ≤ coExp G * AddMonoid.exponent G + 15 := by
                        nlinarith only [hd6, he18]
                      omega
                    rcases hq_le2 with rfl | rfl
                    · -- (d, e) = (6, 6), k ∈ {7, 8}
                      have he6 : AddMonoid.exponent G = 6 := by omega
                      rw [hd6, he6] at hgen_ok hcardG hdav eqv
                      have hk78 : k = 7 ∨ k = 8 := by omega
                      rcases hk78 with rfl | rfl
                      · -- (6, 6), len = 8: apply zmod6_sq_len8_boundary!
                        have h0_6 := (zero_notMem_subseqSums_comp_addEquiv eqv a).mpr h0
                        have hgen_6 : AddSubgroup.closure (Set.range (eqv ∘ a)) = ⊤ := by
                          have h1 : (⇑eqv '' Set.range a) = (eqv.toAddMonoidHom '' Set.range a) := rfl
                          rw [Set.range_comp, h1, ← AddMonoidHom.map_closure, hgen]
                          rw [eq_top_iff]; intro z _
                          exact ⟨eqv.symm z, trivial, eqv.apply_symm_apply z⟩
                        have hnotbad3_6 : ¬ Bad3 (eqv ∘ a) := by
                          rintro ⟨K6, hK6_cyc, hK6_le3⟩
                          apply hnotbad3
                          let KG := K6.comap eqv.toAddMonoidHom
                          have hKG_cyc : IsAddCyclic KG := by
                            obtain ⟨x, hx⟩ := hK6_cyc
                            refine ⟨⟨eqv.symm x.1, by change eqv (eqv.symm x.1) ∈ K6; rw [eqv.apply_symm_apply]; exact x.2⟩,
                              fun ⟨y, hy⟩ => ?_⟩
                            obtain ⟨m, hm⟩ := hx ⟨eqv y, hy⟩
                            refine ⟨m, Subtype.ext ?_⟩
                            have : m • x.1 = eqv y := congrArg Subtype.val hm
                            apply eqv.injective
                            change eqv (m • eqv.symm x.1) = eqv y
                            rw [map_zsmul, eqv.apply_symm_apply, this]
                          refine ⟨KG, hKG_cyc, ?_⟩
                          exact hK6_le3
                        have hno2_6 : ∀ i : Fin 8, addOrderOf ((eqv ∘ a) i) ≠ 2 := fun i => by
                          change addOrderOf (eqv (a i)) ≠ 2
                          rw [AddEquiv.addOrderOf_eq]; exact hex2 i
                        have hbd_6 : ∀ i : Fin 8, (((eqv ∘ a) i +ᵥ subseqSums (eqv ∘ a)) \ subseqSums (eqv ∘ a)).card ≤ 4 := by
                          intro i
                          have heq_s : subseqSums (eqv ∘ a) = A.image eqv := subseqSums_comp_addEquiv eqv a
                          rw [heq_s]
                          have hbij : ((eqv (a i) +ᵥ A.image eqv) \ A.image eqv).card = ((a i +ᵥ A) \ A).card := by
                            symm; refine Finset.card_bij (fun z _ => eqv z) ?_ (fun _ _ _ _ h => eqv.injective h) ?_
                            · intro z hz; rcases mem_sdiff.mp hz with ⟨h1, h2⟩
                              rcases Finset.mem_vadd_finset.mp h1 with ⟨w, hw, rfl⟩
                              refine mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨eqv w, mem_image_of_mem eqv hw, by
                                rw [vadd_eq_add, ← map_add]; rfl⟩, fun hm => h2 ?_⟩
                              rcases mem_image.mp hm with ⟨w', hw', he⟩; rwa [← eqv.injective he]
                            · intro z hz; rcases mem_sdiff.mp hz with ⟨h1, h2⟩
                              rcases Finset.mem_vadd_finset.mp h1 with ⟨w, hw, rfl⟩
                              rcases mem_image.mp hw with ⟨u, hu, rfl⟩
                              refine ⟨a i +ᵥ u, mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨u, hu, rfl⟩,
                                fun hm => h2 (by rw [vadd_eq_add, ← map_add]; exact mem_image_of_mem eqv hm)⟩,
                                by rw [vadd_eq_add, map_add]; rfl⟩
                          change ((eqv (a i) +ᵥ A.image eqv) \ A.image eqv).card ≤ 4
                          rw [hbij]; exact hXbd (a i) (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
                        have hcard_6 := card_subseqSums_comp_addEquiv eqv a
                        exact zmod6_sq_len8_boundary (eqv ∘ a) h0_6 hgen_6 hnotbad3_6 hno2_6 hbd_6
                          (by rw [hcard_6]; change 16 < A.card; omega)
                          (by rw [hcard_6]; change A.card ≤ 23; omega)
                      · -- (6, 6), len = 9: apply zmod6_sq_len9!
                        have h0_6 := (zero_notMem_subseqSums_comp_addEquiv eqv a).mpr h0
                        have h29 := zmod6_sq_len9 (eqv ∘ a) h0_6
                        rw [card_subseqSums_comp_addEquiv eqv a] at h29
                        change 29 ≤ A.card at h29; omega
                    · -- (d, e) = (6, 12), k = 14 (len = 15 = d + e - 3): |B| <= 13!
                      have he12 : AddMonoid.exponent G = 12 := by omega
                      rw [hd6, he12] at hgen_ok hcardG hdav
                      have hk14 : k = 14 := by omega
                      subst hk14
                      have hsf := compl_sumFree_of_len_eq_dav_sub_two hG (by omega) a h0
                      have hB_le13 : (Finset.univ \ A).card ≤ 13 := by
                        by_cases hex5 : ∃ i₀ : Fin 15, 5 ≤ addOrderOf (a i₀)
                        · rcases hex5 with ⟨i₀, hi₀⟩
                          let H := AddSubgroup.closure ({a i₀} : Set G)
                          have hH_eq : H = AddSubgroup.zmultiples (a i₀) := by simp [H, AddSubgroup.zmultiples_eq_closure]
                          have hH_cyc : IsAddCyclic H := by rw [hH_eq]; exact isAddCyclic_zmultiples_aux (a i₀)
                          have hH_card : 5 ≤ Fintype.card H := by
                            have : Fintype.card H = addOrderOf (a i₀) := by rw [← Nat.card_eq_fintype_card, hH_eq, Nat.card_zmultiples]
                            omega
                          have hQ_card : 5 ≤ Fintype.card (G ⧸ H) :=
                            (by omega : 5 ≤ coExp G).trans (coExp_le_card_quotient_of_cyclic hG H hH_cyc)
                          exact sumFree_complement_le_13 X A (a i₀) (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩)
                            hX0 hXgen hXbd h0 ((mem_subseqSums_iff a _).mpr ⟨{i₀}, ⟨i₀, by simp⟩, by simp⟩)
                            (by omega) hH_card hQ_card hsf
                        · push Not at hex5
                          have h34 : ∀ i : Fin 15, addOrderOf (a i) = 3 ∨ addOrderOf (a i) = 4 := fun i => by
                            have hnz : a i ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using h⟩)
                            have hge2 := addOrderOf_ge_two hnz; have hne2 := hex2 i; have hlt5 := hex5 i; omega
                          have hex3 : ∃ i₃ : Fin 15, addOrderOf (a i₃) = 3 := by
                            by_contra hall; push Not at hall
                            have h4G : ∀ x : G, 4 • x = 0 := fun x => by
                              have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                              have hle : AddSubgroup.closure (Set.range a) ≤ (nsmulAddMonoidHom 4).ker := by
                                rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩
                                have h4 : addOrderOf (a i) = 4 := by rcases h34 i with h3 | h4; exact absurd h3 (hall i); exact h4
                                change 4 • a i = 0; rw [← h4]; exact addOrderOf_nsmul_eq_zero (a i)
                              exact hle hx
                            have := Nat.le_of_dvd (by omega) (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h4G); omega
                          have hex4 : ∃ i₄ : Fin 15, addOrderOf (a i₄) = 4 := by
                            by_contra hall; push Not at hall
                            have h3G : ∀ x : G, 3 • x = 0 := fun x => by
                              have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                              have hle : AddSubgroup.closure (Set.range a) ≤ (nsmulAddMonoidHom 3).ker := by
                                rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩
                                have h3 : addOrderOf (a i) = 3 := by rcases h34 i with h3 | h4; exact h3; exact absurd h4 (hall i)
                                change 3 • a i = 0; rw [← h3]; exact addOrderOf_nsmul_eq_zero (a i)
                              exact hle hx
                            have := Nat.le_of_dvd (by omega) (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h3G); omega
                          rcases hex3 with ⟨i₃, hi3⟩; rcases hex4 with ⟨i₄, hi4⟩
                          let H := AddSubgroup.closure ({a i₃, a i₄} : Set G)
                          have hH_card12 : Fintype.card H = 12 := by
                            let φ : ZMod 3 × ZMod 4 → H := fun p =>
                              ⟨p.1.val • a i₃ + p.2.val • a i₄, H.add_mem
                                (H.nsmul_mem (AddSubgroup.subset_closure (by simp)) _)
                                (H.nsmul_mem (AddSubgroup.subset_closure (by simp)) _)⟩
                            have hH_le12 : Fintype.card H ≤ 12 := by
                              have hsurj : Function.Surjective φ := by
                                rintro ⟨x, hx⟩
                                have hle : H ≤ AddSubgroup.zmultiples (a i₃) ⊔ AddSubgroup.zmultiples (a i₄) := by
                                  rw [AddSubgroup.closure_le]; intro w hw
                                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
                                  rcases hw with rfl | rfl
                                  · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
                                  · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
                                rcases AddSubgroup.mem_sup.mp (hle hx) with ⟨_, ⟨z1, rfl⟩, _, ⟨z2, rfl⟩, rfl⟩
                                refine ⟨((z1 : ZMod 3), (z2 : ZMod 4)), Subtype.ext ?_⟩
                                have h1 : (z1 : ZMod 3).val • a i₃ = z1 • a i₃ :=
                                  zsmul_eq_zmod_val_nsmul (a i₃) (hi3 ▸ addOrderOf_nsmul_eq_zero (a i₃)) z1
                                have h2 : (z2 : ZMod 4).val • a i₄ = z2 • a i₄ :=
                                  zsmul_eq_zmod_val_nsmul (a i₄) (hi4 ▸ addOrderOf_nsmul_eq_zero (a i₄)) z2
                                exact congrArg₂ (· + ·) h1 h2
                              exact (Fintype.card_le_of_surjective φ hsurj).trans (by decide)
                            have hd3 : 3 ∣ Fintype.card H := by
                              have : addOrderOf (⟨a i₃, AddSubgroup.subset_closure (by simp)⟩ : H) = 3 := by
                                rw [← hi3]; exact (AddSubgroup.addOrderOf_coe _).symm
                              rw [← this]; exact addOrderOf_dvd_card
                            have hd4 : 4 ∣ Fintype.card H := by
                              have : addOrderOf (⟨a i₄, AddSubgroup.subset_closure (by simp)⟩ : H) = 4 := by
                                rw [← hi4]; exact (AddSubgroup.addOrderOf_coe _).symm
                              rw [← this]; exact addOrderOf_dvd_card
                            exact le_antisymm hH_le12 (Nat.le_of_dvd Fintype.card_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd3 hd4))
                          have hQ_ge5 : 5 ≤ Fintype.card (G ⧸ H) := by
                            have hlag : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
                              rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                              exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
                            rw [hcardG, hH_card12] at hlag; omega
                          exact (zmod12_complement_le_12 X A (a i₃) (a i₄)
                            (mem_image.mpr ⟨i₃, mem_univ _, rfl⟩) (mem_image.mpr ⟨i₄, mem_univ _, rfl⟩)
                            hi3 hi4 hX0 hXgen hXbd (by omega) hQ_ge5).trans (by omega)
                      omega
                  · -- d = 7: e = 7 (since e >= 14 gives (7-5)(14-5) = 18 >= 10!), k ∈ {9, 10} -> prime_bollobas_leader!
                    rcases hde with ⟨q, hq⟩
                    have hq1 : q = 1 := by
                      by_contra hne
                      have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
                      have hq2 : 2 ≤ q := by omega
                      have he14 : 14 ≤ AddMonoid.exponent G := by nlinarith only [hq, hq2, hd7]
                      have : 5 * coExp G + 5 * AddMonoid.exponent G ≤ coExp G * AddMonoid.exponent G + 15 := by
                        nlinarith only [hd7, he14]
                      omega
                    have he7 : AddMonoid.exponent G = 7 := by rw [hq, hd7, hq1, mul_one]
                    rw [hd7, he7] at hgen_ok hcardG hdav eqv
                    have hk910 : k = 9 ∨ k = 10 := by omega
                    have h0_7 := (zero_notMem_subseqSums_comp_addEquiv eqv a).mpr h0
                    rcases hk910 with rfl | rfl
                    · have h34 := OMA.OpGLimitingSubsequenceSumsH1.prime_bollobas_leader 7 4 (by decide) (by omega)
                        (eqv ∘ a) h0_7
                      rw [card_subseqSums_comp_addEquiv eqv a] at h34
                      change 7 * 5 - 1 ≤ A.card at h34; omega
                    · have h41 := OMA.OpGLimitingSubsequenceSumsH1.prime_bollobas_leader 7 5 (by decide) (by omega)
                        (eqv ∘ a) h0_7
                      rw [card_subseqSums_comp_addEquiv eqv a] at h41
                      change 7 * 6 - 1 ≤ A.card at h41; omega
                  · -- d = 8: e = 8 (since e >= 16 gives (8-5)(16-5) = 33 >= 10!), k = 12 (len = 13 = d + e - 3): |B| <= 13!
                    rcases hde with ⟨q, hq⟩
                    have hq1 : q = 1 := by
                      by_contra hne
                      have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
                      have hq2 : 2 ≤ q := by omega
                      have he16 : 16 ≤ AddMonoid.exponent G := by nlinarith only [hq, hq2, hd8]
                      have : 5 * coExp G + 5 * AddMonoid.exponent G ≤ coExp G * AddMonoid.exponent G + 15 := by
                        nlinarith only [hd8, he16]
                      omega
                    have he8 : AddMonoid.exponent G = 8 := by rw [hq, hd8, hq1, mul_one]
                    rw [hd8, he8] at hgen_ok hcardG hdav
                    have hk12 : k = 12 := by omega
                    subst hk12
                    have hsf := compl_sumFree_of_len_eq_dav_sub_two hG (by omega) a h0
                    -- In ZMod 8 x ZMod 8 with all orders != 2, some element has order 8 (else all have order 4 -> exp | 4)!
                    have hex8 : ∃ i₀ : Fin 13, 5 ≤ addOrderOf (a i₀) := by
                      by_contra hall; push Not at hall
                      have h4G : ∀ x : G, 4 • x = 0 := fun x => by
                        have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                        have hle : AddSubgroup.closure (Set.range a) ≤ (nsmulAddMonoidHom 4).ker := by
                          rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩
                          have hdvd8 : addOrderOf (a i) ∣ 8 :=
                            he8 ▸ addOrderOf_dvd_of_nsmul_eq_zero (AddMonoid.exponent_nsmul_eq_zero (a i))
                          have hlt5 := hall i
                          have hne2 := hex2 i
                          have hnz : a i ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using h⟩)
                          have hge2 := addOrderOf_ge_two hnz
                          have h4 : addOrderOf (a i) = 4 := by
                            rcases hdvd8 with ⟨m, hm⟩
                            have h34 : addOrderOf (a i) = 3 ∨ addOrderOf (a i) = 4 := by omega
                            rcases h34 with h3 | h4
                            · rw [h3] at hm; omega
                            · exact h4
                          change 4 • a i = 0; rw [← h4]; exact addOrderOf_nsmul_eq_zero (a i)
                        exact hle hx
                      have := Nat.le_of_dvd (by omega) (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h4G); omega
                    rcases hex8 with ⟨i₀, hi₀⟩
                    let H := AddSubgroup.closure ({a i₀} : Set G)
                    have hH_eq : H = AddSubgroup.zmultiples (a i₀) := by simp [H, AddSubgroup.zmultiples_eq_closure]
                    have hH_cyc : IsAddCyclic H := by rw [hH_eq]; exact isAddCyclic_zmultiples_aux (a i₀)
                    have hH_card : 5 ≤ Fintype.card H := by
                      have : Fintype.card H = addOrderOf (a i₀) := by rw [← Nat.card_eq_fintype_card, hH_eq, Nat.card_zmultiples]
                      omega
                    have hQ_card : 5 ≤ Fintype.card (G ⧸ H) :=
                      (by omega : 5 ≤ coExp G).trans (coExp_le_card_quotient_of_cyclic hG H hH_cyc)
                    have hB_le13 := sumFree_complement_le_13 X A (a i₀) (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩)
                      hX0 hXgen hXbd h0 ((mem_subseqSums_iff a _).mpr ⟨{i₀}, ⟨i₀, by simp⟩, by simp⟩)
                      (by omega) hH_card hQ_card hsf
                    omega

/-- Main target theorem H4 (t = 4): every zero-free sequence of length n + 3 in ZMod n x ZMod n
(n >= 5) has at least 5n - 1 distinct nonempty subsequence sums. -/
theorem H4_proof : OMA_T1Dispatch.H4 := by
  intro n hn a h0
  classical
  have : NeZero n := ⟨by omega⟩
  have hG : HasRankLeTwo (ZMod n × ZMod n) := hasRankLeTwo_zmod_prod n
  let H := AddSubgroup.closure (Set.range a)
  let aH : Fin (n - 1 + 4) → H := fun i => ⟨a i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have hH_rk : HasRankLeTwo H := hasRankLeTwo_subgroup hG H
  have h0H : 0 ∉ subseqSums aH := by
    intro hm; apply h0
    rw [← subseqSums_restrict H a (fun i => AddSubgroup.subset_closure ⟨i, rfl⟩)]
    exact mem_image.mpr ⟨0, hm, rfl⟩
  have hgenH : AddSubgroup.closure (Set.range aH) = ⊤ := closure_range_restrict a
  have hcard_eq : (subseqSums aH).card = (subseqSums a).card := by
    rw [← subseqSums_restrict H a (fun i => AddSubgroup.subset_closure ⟨i, rfl⟩),
        Finset.card_image_of_injective _ Subtype.val_injective]
  rw [← hcard_eq]
  obtain ⟨hd, he, hde, hcardH, _⟩ := rankLeTwo_params hH_rk
  have hexp_le : AddMonoid.exponent H ≤ n := by
    have hdvd : AddMonoid.exponent H ∣ n :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
        apply Subtype.ext
        change n • x.1 = 0
        ext <;> simp [nsmul_eq_mul]
    exact Nat.le_of_dvd (by omega) hdvd
  have hdav := davenport_rankLeTwo hH_rk aH h0H
  have hco_ge5 : 5 ≤ coExp H := by omega
  by_cases hco5 : coExp H = 5
  · have he_eq : AddMonoid.exponent H = n := by omega
    have hall : ∀ y : H, y ≠ 0 → y ∈ subseqSums aH := by
      intro y hy0
      by_contra hny
      have h0s := zero_notMem_subseqSums_snoc aH y h0H hy0 hny
      have hdav' := davenport_rankLeTwo hH_rk (Fin.snoc (α := fun _ => H) aH (-y)) h0s
      omega
    have heq : subseqSums aH = Finset.univ.erase 0 := by
      ext y
      simp only [mem_erase, mem_univ, and_true]
      exact ⟨fun h h0' => h0H (h0' ▸ h), hall y⟩
    rw [heq, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, hcardH, hco5, he_eq]
    omega
  · have hco6 : 6 ≤ coExp H := by omega
    have hnotbad3 : ¬ Bad3 aH := by
      rintro ⟨K, hK_cyc, hK_le3⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le3
      have hK_card : Fintype.card K ≤ n :=
        (card_cyclic_le_exponent hH_rk K hK_cyc).trans hexp_le
      let S_in := Finset.univ.filter fun i : Fin (n - 1 + 4) => aH i ∈ K
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n - 1 + 4)))) (p := fun i => aH i ∈ K)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hSin_ge : n ≤ S_in.card := by change S_in.card + _ = _ at hpart; omega
      have h0_in : 0 ∉ subseqSumsOn S_in aH :=
        fun h => h0H (subseqSumsOn_mono (Finset.subset_univ S_in) aH h)
      have hin_ge := card_subseqSumsOn_ge_card S_in aH h0_in
      have hsub_K : subseqSumsOn S_in aH ⊆ (Finset.univ.filter fun x : H => x ∈ K).erase 0 := by
        intro x hx
        refine mem_erase.mpr ⟨fun h => h0_in (h ▸ hx), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rcases (mem_subseqSumsOn_iff _ _ _).mp hx with ⟨I, hIS, _, rfl⟩
        exact K.sum_mem fun i hi => (mem_filter.mp (hIS hi)).2
      have hle_K : (subseqSumsOn S_in aH).card ≤ Fintype.card K - 1 := by
        have h0K : (0 : H) ∈ Finset.univ.filter fun x : H => x ∈ K :=
          mem_filter.mpr ⟨mem_univ _, K.zero_mem⟩
        have hc := Finset.card_le_card hsub_K
        rw [Finset.card_erase_of_mem h0K, ← Fintype.card_subtype] at hc
        exact hc
      omega
    have hnotco2 : ¬ Co2Bad1 aH := by
      rintro ⟨L, hLco, hL_le1⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hL_le1
      let S_in := Finset.univ.filter fun i : Fin (n - 1 + 4) => aH i ∈ L
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n - 1 + 4)))) (p := fun i => aH i ∈ L)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hSin_ge : n + 2 ≤ S_in.card := by change S_in.card + _ = _ at hpart; omega
      let eIn : Fin S_in.card ≃ {i : Fin (n - 1 + 4) // i ∈ S_in} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe S_in)).symm
      let aL : Fin S_in.card → L := fun m => ⟨aH (eIn m).1, (mem_filter.mp (eIn m).2).2⟩
      have h0L : 0 ∉ subseqSums aL := by
        intro hm; apply h0H
        rcases (mem_subseqSums_iff aL 0).mp hm with ⟨I, hIne, hIsum⟩
        refine (mem_subseqSums_iff aH 0).mpr ⟨I.image (fun m => (eIn m).1), hIne.image _, ?_⟩
        rw [Finset.sum_image (fun _ _ _ _ h => eIn.injective (Subtype.ext h))]
        have hval := congrArg Subtype.val hIsum
        simpa [aL] using hval
      have hL_rk := hasRankLeTwo_subgroup hH_rk L
      have hLco' : coExp L ≤ 2 := by rw [coExp_congr_fintype _ (Fintype.ofFinite _)]; exact hLco
      have hdavL := davenport_rankLeTwo hL_rk aL h0L
      have hexpL_le : AddMonoid.exponent L ≤ n := by
        have hdvd : AddMonoid.exponent L ∣ AddMonoid.exponent H :=
          AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => Subtype.ext (AddMonoid.exponent_nsmul_eq_zero x.1)
        exact (Nat.le_of_dvd (by omega) hdvd).trans hexp_le
      omega
    have h13 := theorem_1_3 (n - 1 + 4) (by omega) H hH_rk hco6 aH h0H hgenH hnotbad3 hnotco2
    omega

end H4Proof

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.H2 :=
  OMA_T1Dispatch.main OMA_T1Main.t1_ge4 H4Proof.H2_proof H3Proof.H3_proof H4Proof.H4_proof
