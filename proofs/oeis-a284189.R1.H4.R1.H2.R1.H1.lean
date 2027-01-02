import OMAReductions.R_oeis_a284189_R1_H4_R1_H2_R1
import Mathlib

open OMA.S_oeis_a284189 OMA.R_oeis_a284189_R1_H4_R1 in
open Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_oeis_a284189_R1_H4_R1_H2_R1.H1 := by
  intro n k p hp M m hm x y S T a b A B L R D
  have hS : ∀ i, p ∣ val i → x i + y i ≤ 2*M → i ∈ S := fun i d h =>
    mem_filter.mpr ⟨mem_range.mpr (before (by dsimp [x,y] at h; omega)),h,d⟩
  have hB : ∀ i ∈ B, p ∣ val i ∧ (pos i).1+(pos i).2+(n+k) = 2*b i ∧ b i ∈ D := by
    intro i hi
    simp only [B,T,S,mem_filter] at hi
    obtain ⟨⟨⟨-,-,d⟩,h,ev⟩,hb⟩ := hi
    have e : (pos i).1+(pos i).2+(n+k) = 2*b i := by dsimp [b,x,y] at ev ⊢; omega
    exact ⟨d,e,mem_filter.mpr ⟨mem_range.mpr (by omega),i,d,h,e⟩⟩
  have hBD : B.card = D.card := by
    refine card_nbij b (fun i hi => (hB i hi).2.2) (fun i hi j hj e => ?_) (fun z hz => ?_)
    · have := (hB i hi).2.1
      have := (hB j hj).2.1
      exact nonattacking hp (hB i hi).1 (hB j hj).1 (Or.inr (Or.inr (Or.inr (by omega))))
    · obtain ⟨hz,i,d,h,e⟩ := mem_filter.mp hz
      refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hS i d ?_,h,?_⟩,?_⟩,?_⟩
      all_goals simp [b,x,y] at *; omega
  have hL : L.card ≤ (A.filter fun i => y i < x i).card := by
    refine card_le_card_of_surjOn x fun z hz => ?_
    obtain ⟨hz,i,d,h,e⟩ := mem_filter.mp hz
    refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hS i d ?_,?_⟩,h⟩,e⟩
    all_goals simp [a,x,y] at *; omega
  have hR : R.card ≤ (A.filter fun i => ¬ y i < x i).card := by
    refine card_le_card_of_surjOn y fun z hz => ?_
    obtain ⟨hz,i,d,h,e⟩ := mem_filter.mp hz
    refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hS i d ?_,?_⟩,not_lt.mpr h⟩,e⟩
    all_goals simp [a,x,y] at *; omega
  have hI : A.image a ∪ B.image b ⊆ L ∪ D ∪ (R ∪ D) := by
    refine union_subset (image_subset_iff.mpr fun i hi => ?_)
      (image_subset_iff.mpr fun i hi => mem_union_left _ (mem_union_right _ (hB i hi).2.2))
    simp only [A,S,mem_filter] at hi
    obtain ⟨⟨-,-,d⟩,h⟩ := hi
    rcases lt_or_ge (y i) (x i) with c | c
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_range.mpr (by omega),i,d,c,(max_eq_left c.le).symm⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_range.mpr (by omega),i,d,c,(max_eq_right c).symm⟩))
  refine ⟨hBD,?_⟩
  have := card_le_card hI
  have := card_union_add_card_inter (L ∪ D) (R ∪ D)
  have := card_union_add_card_inter L D
  have := card_union_add_card_inter R D
  have := card_le_card (subset_inter subset_union_right subset_union_right : D ⊆ (L ∪ D) ∩ (R ∪ D))
  have := card_filter_add_card_filter_not (s := A) fun i => y i < x i
  omega
