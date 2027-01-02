import OMAStatements.S_mo_464279_c2
open Finset OMA.S_mo_464279_c2

private lemma ends_sub (P : Finset (ℕ × ℕ)) (S : Finset ℕ) :
    ends P ⊆ S ↔ ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S := by
  simp [ends, union_subset_iff, image_subset_iff, forall_and]

private lemma detect {n r : ℕ} {S : Finset ℕ} (hs : S ⊆ range (n+1)) :
    r ≤ thickness n S ↔ ∃ B ∈ blocks n r, B ⊆ S := by
  have aux : r ≤ thickness n S ↔ ∃ j ∈ range (2*n+1), r ≤ (diagCells S j).card := by
    by_cases hr : r = 0
    · subst r
      exact iff_of_true (Nat.zero_le _) ⟨0,mem_range.mpr (by omega),Nat.zero_le _⟩
    unfold thickness
    exact Finset.le_sup_iff (show (⊥ : ℕ) < r from Nat.pos_of_ne_zero hr)
  rw [aux]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨P,hm⟩ := powersetCard_nonempty.mpr h
    obtain ⟨hP,hc⟩ := mem_powersetCard.mp hm
    refine ⟨ends P, mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨P,
      mem_powersetCard.mpr ⟨?_,hc⟩,rfl⟩⟩, (ends_sub _ _).mpr ?_⟩
    · intro p hp
      obtain ⟨hm,he⟩ := mem_filter.mp (hP hp)
      exact mem_filter.mpr ⟨mem_product.mpr ((mem_product.mp hm).imp (@hs _) (@hs _)),he⟩
    · exact fun p hp => mem_product.mp (mem_filter.mp (hP hp)).1
  · rintro ⟨B,hB,h⟩
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hB
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hj'
    obtain ⟨hp,hc⟩ := mem_powersetCard.mp hP
    refine ⟨j,hj,hc ▸ card_le_card (show P ⊆ diagCells S j from ?_)⟩
    exact fun p hm => mem_filter.mpr ⟨mem_product.mpr ((ends_sub _ _).mp h p hm),
      (mem_filter.mp (hp hm)).2⟩

private lemma expandCount {n : ℕ} (r : ℕ) {S : Finset ℕ} (hs : S ⊆ range (n+1)) :
    (if thickness n S < r then (1 : ℤ) else 0) =
      ∑ A ∈ (blocks n r).powerset, (-1 : ℤ)^A.card *
        (if A.biUnion id ⊆ S then 1 else 0) := by
  let f := fun B : Finset ℕ => (-1 : ℤ) * (if B ⊆ S then 1 else 0)
  trans ∏ B ∈ blocks n r, (f B + 1)
  · split
    next h =>
      symm
      apply prod_eq_one
      intro B hb
      have hn : ¬ B ⊆ S := fun hh => h.not_ge ((detect hs).mpr ⟨B,hb,hh⟩)
      simp [f,hn]
    next h =>
      obtain ⟨B,hb,hh⟩ := (detect hs).mp (le_of_not_gt h)
      exact (prod_eq_zero hb (by simp [f,hh])).symm
  · rw [prod_add_one]
    apply sum_congr rfl
    intro A _
    simp only [f,prod_mul_distrib,prod_const,prod_boole,biUnion_subset_iff_forall_subset,id]

private lemma cumulative (n r : ℕ) : F n r =
    ∑ S ∈ (range (n+1)).powerset, if thickness n S < r then (1 : ℤ) else 0 := by
  symm
  calc
    _ = ∑ S ∈ (range (n+1)).powerset, ∑ A ∈ (blocks n r).powerset,
        (-1 : ℤ)^A.card * (if A.biUnion id ⊆ S then 1 else 0) :=
      sum_congr rfl fun _ h => expandCount r (mem_powerset.mp h)
    _ = F n r := by
      rw [sum_comm]
      unfold F
      apply sum_congr rfl
      intro A ha
      have hu : A.biUnion id ⊆ range (n+1) := by
        apply biUnion_subset_iff_forall_subset.mpr
        intro B hb
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_powerset.mp ha hb)
        obtain ⟨P,hp,rfl⟩ := mem_image.mp hj
        exact (ends_sub _ _).mpr fun p hm =>
          mem_product.mp (mem_filter.mp ((mem_powersetCard.mp hp).1 hm)).1
      have he : ((range (n+1)).powerset.filter fun S => A.biUnion id ⊆ S) =
          Icc (A.biUnion id) (range (n+1)) := by
        ext S
        simp [Finset.le_iff_subset,and_comm]
      rw [← mul_sum, sum_boole, he, card_Icc_finset hu, card_range]
      norm_cast

theorem OMA.solution : type_of% @OMA.S_mo_464279_c2.main := by
  intro n k
  rw [cumulative,cumulative,← sum_sub_distrib,T,← sum_boole]
  apply sum_congr rfl
  intro S _
  split_ifs <;> omega

