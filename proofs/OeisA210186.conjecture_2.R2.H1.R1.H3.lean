import OMAReductions.R_OeisA210186_conjecture_2_R2_H1_R1
import Mathlib

/-! Primorial band estimates. -/

open Finset

theorem OMA.solution : OMA.R_OeisA210186_conjecture_2_R2_H1_R1.H3 := by
  intro l u hu A D
  let B := (range (l+1)).filter Nat.Prime
  let C := (Ioo l u).filter Nat.Prime
  have dis : Disjoint B C := by
    apply disjoint_left.mpr
    intro p hp hq
    have := mem_range.mp (mem_filter.mp hp).1
    have := (mem_Ioo.mp (mem_filter.mp hq).1).1
    omega
  have join : (range u).filter Nat.Prime = B ∪ C := by
    ext p
    simp only [B,C,mem_filter,mem_range,mem_union,mem_Ioo]
    grind
  refine ⟨?_,?_,?_⟩
  · change (∏ p ∈ (range u).filter Nat.Prime, p) = (∏ p ∈ B, p) * ∏ p ∈ C, p
    rw [join,prod_union dis]
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr
      (fun e => disjoint_left.mp dis hp (e.symm ▸ hq))
  · exact prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
