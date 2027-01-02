import OMAReductions.R_oeis_a006562_R1

-- Credit: @marcellantal
-- Step H2 of oeis-a006562.R1: the packing loss is negligible (squeeze).

open Filter Topology

theorem OMA.solution : OMA.R_oeis_a006562_R1.H2 := by
  intro A B c hAB hB
  have hnat : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℕ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hnat
    refine this.congr (fun x => ?_)
    simp
  have h2 : Tendsto (fun x : ℕ => 1 / Real.log x) atTop (𝓝 0) := by
    have := (Real.tendsto_log_atTop.comp hnat).inv_tendsto_atTop
    refine this.congr (fun x => ?_)
    simp
  have hup : Tendsto (fun x : ℕ => B x * Real.log x ^ 2 / x + (Real.log x ^ 2 / x + 1 / Real.log x))
      atTop (𝓝 c) := by
    simpa using hB.add (h1.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hB hup ?_ ?_
  · filter_upwards [hAB, eventually_ge_atTop 2] with x hx hx2
    have hxr : (1 : ℝ) < x := by exact_mod_cast hx2
    have hx0 : (0 : ℝ) < x := by linarith
    have hnn : 0 ≤ Real.log x ^ 2 / x := by positivity
    have := mul_le_mul_of_nonneg_right hx.1 hnn
    calc B x * Real.log x ^ 2 / x = B x * (Real.log x ^ 2 / x) := by ring
      _ ≤ A x * (Real.log x ^ 2 / x) := this
      _ = A x * Real.log x ^ 2 / x := by ring
  · filter_upwards [hAB, eventually_ge_atTop 2] with x hx hx2
    have hxr : (1 : ℝ) < x := by exact_mod_cast hx2
    have hx0 : (0 : ℝ) < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos hxr
    have hnn : 0 ≤ Real.log x ^ 2 / x := by positivity
    have := mul_le_mul_of_nonneg_right hx.2 hnn
    have heq : (B x + 1 + x / Real.log x ^ 3) * (Real.log x ^ 2 / x) =
        B x * Real.log x ^ 2 / x + (Real.log x ^ 2 / x + 1 / Real.log x) := by
      field_simp
      ring
    calc A x * Real.log x ^ 2 / x = A x * (Real.log x ^ 2 / x) := by ring
      _ ≤ (B x + 1 + x / Real.log x ^ 3) * (Real.log x ^ 2 / x) := this
      _ = _ := heq
