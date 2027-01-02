import OMAStatements.S_mo_406448_c2

open Complex

private theorem shifted {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    ‖betaIntegral (s + 1) (z + 1)‖ ≤ 1 := by
  simp only [betaIntegral, add_sub_cancel_right]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  intro x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have h := sub_nonneg.mpr hx.2
  rw [norm_mul, ← ofReal_one, ← ofReal_sub,
    norm_cpow_eq_rpow_re_of_pos hx.1, norm_cpow_eq_rpow_re_of_nonneg h hz.ne']
  exact mul_le_one₀ (Real.rpow_le_one hx.1.le hx.2 hs.le) (by positivity)
    (Real.rpow_le_one h (sub_le_self _ hx.1.le) hz.le)

theorem OMA.solution : type_of% @OMA.S_mo_406448_c2.main := by
  intro s z hs _ hz _ si zi
  have a : 10 < ‖s‖ := si.trans_le ((le_abs_self _).trans (abs_im_le_norm s))
  have b : 10 < ‖z‖ := zi.trans_le ((le_abs_self _).trans (abs_im_le_norm z))
  have sn : s ≠ 0 := by intro e; simp [e] at hs
  have zn : z ≠ 0 := by intro e; simp [e] at hz
  have hp : 0 < (s + z).re := by simp only [add_re]; linarith
  have gn := Gamma_ne_zero_of_re_pos hp
  have un : s + z ≠ 0 := by intro e; simp [e] at hp
  have vn : s + z + 1 ≠ 0 := by
    intro e
    have p : 0 < (s + z + 1).re := by rw [add_re, one_re]; linarith
    simp [e] at p
  have eq := Gamma_mul_Gamma_eq_betaIntegral (s := s + 1) (t := z + 1)
    (by rw [add_re, one_re]; linarith) (by rw [add_re, one_re]; linarith)
  rw [show s + 1 + (z + 1) = s + z + 1 + 1 by ring,
    Gamma_add_one _ sn, Gamma_add_one _ zn, Gamma_add_one _ vn, Gamma_add_one _ un] at eq
  rw [le_div_iff₀ (mul_pos (norm_pos_iff.mpr sn) (norm_pos_iff.mpr zn)),
    ← norm_mul, ← norm_mul,
    show Gamma s * Gamma z / Gamma (s + z) * (s * z) =
      (s + z + 1) * (s + z) * betaIntegral (s + 1) (z + 1) by
        field_simp
        linear_combination eq,
    norm_mul, norm_mul]
  have c : ‖s + z + 1‖ ≤ 21 / 20 * (‖s‖ + ‖z‖) := by
    have d := norm_add_le (s + z) 1
    rw [norm_one] at d
    linarith [norm_add_le s z]
  calc
    _ ≤ 21 / 20 * (‖s‖ + ‖z‖) * (‖s‖ + ‖z‖) * 1 :=
      mul_le_mul (mul_le_mul c (norm_add_le s z) (norm_nonneg _) (by positivity))
        (shifted hs hz) (norm_nonneg _) (by positivity)
    _ = _ := by ring
