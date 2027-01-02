import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R2_H2_R1
import Mathlib

-- Credit: @PaulClark4AWC

open Real
open scoped ArithmeticFunction.sigma

/-- Robin's inequality at `n = 5041 = 71 ^ 2`: `σ(5041) = 1 + 71 + 5041 = 5113`, while
`exp γ > 3/2` (from `γ > 1/2` and `exp x ≥ 1 + x`) and `log (log 5041) > log 2 > 0.693`
(from `exp 2 < 7.39 < 5041`), so the right-hand side exceeds `3/2 · 5041 · 0.693 > 5240`. -/
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R2_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  have h71 : Nat.Prime 71 := by norm_num
  have hσ : σ 1 5041 = 5113 := by
    rw [show (5041 : ℕ) = 71 ^ 2 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow h71]
    norm_num [Finset.sum_range_succ]
  rw [hσ]
  push_cast
  -- lower bound for `exp γ`
  have hγ : (3 : ℝ) / 2 < exp eulerMascheroniConstant := by
    have h1 := Real.add_one_le_exp eulerMascheroniConstant
    have h2 := Real.one_half_lt_eulerMascheroniConstant
    linarith
  -- lower bound for `log 5041`
  have hl : (2 : ℝ) < log 5041 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    have he3 : exp 1 < 3 := lt_trans he (by norm_num)
    rw [h2]
    calc exp 1 * exp 1 < 3 * 3 := mul_lt_mul'' he3 he3 he0.le he0.le
      _ < 5041 := by norm_num
  -- lower bound for `log (log 5041)`
  have hll : log 2 < log (log 5041) := Real.log_lt_log (by norm_num) hl
  have hlog2 := Real.log_two_gt_d9
  have hB : (0.6931471803 : ℝ) ≤ log (log 5041) := by linarith
  have key : (3 / 2 : ℝ) * 5041 * 0.6931471803 ≤
      exp eulerMascheroniConstant * 5041 * log (log 5041) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hγ.le (by norm_num)) hB (by norm_num)
    positivity
  norm_num at key
  linarith
