import OMAReductions.R_FlintCooksonHills_flint_hills_series_converges_R4

/- On the non-resonant terms `sin (n + 1) ^ 2 ≥ 1 / (2 (n + 1))`, so each term is at most
`2 / (n + 1) ^ 2`; the subseries is summable by comparison with `∑ 1 / n ^ 2`. -/

theorem OMA.solution : OMA.R_FlintCooksonHills_flint_hills_series_converges_R4.H1 := by
  have hs : Summable (fun n : ℕ => 2 * (1 / (((n + 1 : ℕ) : ℝ) ^ 2))) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · split_ifs <;> positivity
  · split_ifs with hc
    · have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      set x : ℝ := ((n + 1 : ℕ) : ℝ) with hxdef
      set s : ℝ := Real.sin x ^ 2 with hsdef
      have hx0 : x ≠ 0 := hx.ne'
      have ha : 0 < x ^ 3 * (1 / (2 * x)) := by positivity
      calc 1 / (x ^ 3 * s) ≤ 1 / (x ^ 3 * (1 / (2 * x))) :=
            one_div_le_one_div_of_le ha (by gcongr)
        _ = 2 * (1 / x ^ 2) := by field_simp
    · positivity
