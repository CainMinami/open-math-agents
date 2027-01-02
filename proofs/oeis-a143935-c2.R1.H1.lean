import OMAReductions.R_oeis_a143935_c2_R1

/-! For the obstruction at base 15 in @thatoneguy006's formulation
(T. D. Noe's endpoint), 103/59 separates the two logarithmic bounds. -/
open Real

theorem OMA.solution : OMA.R_oeis_a143935_c2_R1.H1 := by
  intro t ht
  have lower := log_lt_log (by positivity : 0 < (113:ℝ)^59)
    (by norm_num : (113:ℝ)^59 < 15^103)
  have upper := log_lt_log (by positivity : 0 < (16:ℝ)^103)
    (by norm_num : (16:ℝ)^103 < 127^59)
  rw [log_pow, log_pow] at lower upper
  norm_num only [Nat.cast_ofNat] at lower upper
  have h16 : 0 < log 16 := log_pos (by norm_num)
  refine ⟨max t (103/59), le_max_left _ _, ?_, ?_⟩
  · apply lt_of_lt_of_le _ (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 15)
      (le_max_right t (103/59)))
    rw [← log_lt_log_iff (by norm_num) (by positivity), log_rpow (by norm_num)]
    linarith
  · rw [← log_lt_log_iff (by positivity) (by norm_num), log_rpow (by norm_num),
      ← lt_div_iff₀ h16]
    exact max_lt ht ((lt_div_iff₀ h16).2 (by linarith))


