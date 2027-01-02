import OMAReductions.R_OeisA7918_conjecture2_R1_H1_R1_H1_R1
import Mathlib

/-! A rational lower estimate using only logs of 2, 3 and 5. -/

theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R1_H1_R1_H1_R1.H1 := by
  intro p hp
  have hc : (3:ℝ)^3 * 10^18 ≤ p := by
    have hp' : (27:ℝ) * 10^18 ≤ p := by exact_mod_cast hp
    norm_num at hp' ⊢
    exact hp'
  have h := Real.log_le_log (by positivity) hc
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_ten_eq] at h
  norm_num at h
  have ht : (44.73:ℝ) < Real.log p := by
    linarith [Real.log_three_gt_d9, Real.log_two_gt_d9, Real.log_five_gt_d9]
  exact lt_trans (by norm_num : (2000:ℝ) < 44.73^2)
    (pow_lt_pow_left₀ ht (by norm_num) (by decide : 2 ≠ 0))
