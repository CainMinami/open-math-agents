import OMAReductions.R_oeis_a215970_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a215970_R1_H1_R1.H1 := by
  intro x hx hu
  have hp : 0 < 1-x := by linarith
  have log₁ := Real.log_le_sub_one_of_pos hp
  have log₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, inv_eq_one_div] at log₂
  have h : 1 / (1-x) ≤ 1 + x + 2*x^2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg x]
