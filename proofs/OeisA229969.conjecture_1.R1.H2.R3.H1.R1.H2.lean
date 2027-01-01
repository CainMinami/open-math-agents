import OMAReductions.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1.H2 := by
  intro A f h
  let B := A.filter (fun a => ∃ p ∈ (f a).primeFactors, p^3 ≤ f a)
  let S := A.filter (fun a => f a < (f a).minFac^3)
  have sub : A ⊆ B ∪ S := by
    intro a ha
    by_cases hr : f a < (f a).minFac^3
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,hr⟩)
    have hm := h a ha
    refine mem_union_left _ (mem_filter.mpr ⟨ha,(f a).minFac,?_,le_of_not_gt hr⟩)
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _,by omega⟩
  exact (card_le_card sub).trans (card_union_le _ _)
