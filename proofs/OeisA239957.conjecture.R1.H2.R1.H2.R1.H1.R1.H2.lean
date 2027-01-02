import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Expand the two-variable norm sum into a convolution of power sums. -/

open Finset

theorem OMA.solution : OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p L e
  simp_rw [add_pow]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs =>
    lhs
    rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring
