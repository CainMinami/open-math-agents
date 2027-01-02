import OMAReductions.R_oeis_a062527_R1_H1_R1
import Mathlib

/-! Local separation for collisions in Pascal's triangle. -/

open OMA.R_oeis_a062527_R1

open Real

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_oeis_a062527_R1_H1_R1.H3 := by
  intro x hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hroot : (8:ℝ) ≤ x ^ ((1:ℝ)/20) := by
    have h := rpow_le_rpow (by norm_num : (0:ℝ) ≤ 8^20) hx
      (by norm_num : (0:ℝ) ≤ 1/20)
    rw [← rpow_natCast, ← rpow_mul (by norm_num : (0:ℝ) ≤ 8)] at h
    norm_num at h
    exact h
  have hs := one_le_rpow hx1 (show (0:ℝ) ≤ 7/10 by norm_num)
  have hb : 8 * x ^ ((7:ℝ)/10) ≤ x ^ ((3:ℝ)/4) := by
    rw [show (3:ℝ)/4 = 1/20 + 7/10 by norm_num, rpow_add hx0]
    exact mul_le_mul_of_nonneg_right hroot (by linarith)
  constructor
  · exact exp_le_exp.mpr (by linarith)
  · have h4 : (4 : ℝ) < exp 4 := by linarith [add_one_le_exp (4:ℝ)]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right h4 (by positivity))
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    linarith
