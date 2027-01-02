import OMAReductions.R_oeis_a377142_R1_H2_R1_H2_R1
import Mathlib

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a377142_R1_H2_R1_H2_R1.H1 := by
  intro S m
  have reverse : (∑ p ∈ S, (S.filter fun q => q+m < p).card) =
      (∑ p ∈ S, (S.filter fun q => p+m < q).card) := by
    simp only [card_filter]
    rw [sum_comm]
  have split (p : ℕ) :
      (S.filter fun q => p+m < q).card + (S.filter fun q => q+m < p).card +
      (S.filter fun q => p ≤ q+m ∧ q ≤ p+m).card = S.card := by
    simp only [card_filter,← sum_add_distrib]
    refine (sum_const_nat (m:=1) ?_).trans (Nat.mul_one _)
    intro q _
    split_ifs <;> omega
  have s := sum_const_nat (s:=S) (fun p _ => split p)
  rw [sum_add_distrib,sum_add_distrib,reverse] at s
  rw [sq,← s,two_mul]
