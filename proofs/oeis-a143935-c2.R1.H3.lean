import OMAReductions.R_oeis_a143935_c2_R1

/-! The logarithmic increments decrease while the logarithms increase.
This gives the ratio monotonicity in @thatoneguy006's formulation. -/
open Real

theorem OMA.solution : OMA.R_oeis_a143935_c2_R1.H3 := by
  intro n d hn hnd
  have a : 1 < (n : ℝ) := by exact_mod_cast hn
  have b : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have x : (0:ℝ) < n := by linarith
  have y : (0:ℝ) < d := by linarith
  have h : ((d:ℝ)+1)/d ≤ ((n:ℝ)+1)/n := by
    rw [div_le_div_iff₀ y x]
    linarith
  have delta := log_le_log (by positivity) h
  rw [log_div (by positivity) y.ne', log_div (by positivity) x.ne'] at delta
  have hmul := mul_le_mul (log_le_log x b) delta
    (sub_nonneg.mpr (log_le_log y (by linarith))) (log_nonneg (by linarith))
  rw [div_le_div_iff₀ (log_pos (by linarith)) (log_pos (by linarith))]
  linarith


