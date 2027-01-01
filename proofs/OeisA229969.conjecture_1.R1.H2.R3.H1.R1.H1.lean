import OMAReductions.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1.H1 := by
  intro n T S h
  let rev := fun a : ℕ × ℕ => (a.1,n-a.1-a.2)
  have sub : S ⊆ T ∪ T.image rev := by
    rintro ⟨x,y⟩ hxy
    rcases h _ hxy with ht | ⟨ht,hle⟩
    · exact mem_union_left _ ht
    · refine mem_union_right _ (mem_image.mpr ⟨(x,n-x-y),ht,?_⟩)
      change y ≤ n-x at hle
      change (x,n-x-(n-x-y)) = (x,y)
      rw [Nat.sub_sub_self hle]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by
    rw [two_mul]
    exact Nat.add_le_add_left card_image_le _))

