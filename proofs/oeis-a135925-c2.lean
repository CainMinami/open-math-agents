import OMAStatements.S_oeis_a135925_c2

open PowerSeries OMA.S_oeis_a135925_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135925_c2.main) := by
  rintro ⟨S, hs, h0, recu⟩
  obtain ⟨U, hu⟩ := X_dvd_iff.mpr (show constantCoeff (S - 1) = 0 by simp [h0])
  have su : S = 1 + X * U := by rw [← hu]; ring
  have eu : 2 * U + X * U ^ 2 = -4 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    rw [su] at hs
    linear_combination hs
  have u0 : constantCoeff U = -2 := by
    have h := congrArg constantCoeff eu
    norm_num [map_ofNat] at h
    linarith
  obtain ⟨V, hv⟩ := X_dvd_iff.mpr (show constantCoeff (U + 2) = 0 by simp [u0, map_ofNat])
  have ev : 2 * V + U ^ 2 = 0 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    rw [mul_add, mul_left_comm X 2, ← hv]
    linear_combination eu
  have v0 : constantCoeff V = -2 := by
    have h := congrArg constantCoeff ev
    norm_num [u0, map_ofNat] at h
    linarith
  have sv : S = 1 - 2 * X + X ^ 2 * V := by
    rw [su, pow_two, mul_assoc X X, ← hv]
    ring
  let P := (X ^ 2 + X - 1) * (1 + 2 * X + S) *
    (-4 + (3 * X - 1) * V) ^ 2 * (4 + (1 - X) * V)
  have fac : gf S = X ^ 6 * P := by
    have b : 1 - 5 * X + 2 * X ^ 2 + (3 * X - 1) * S =
        X ^ 2 * (-4 + (3 * X - 1) * V) := by rw [sv]; ring
    have c : -1 + 3 * X + 2 * X ^ 2 + (1 - X) * S =
        X ^ 2 * (4 + (1 - X) * V) := by rw [sv]; ring
    unfold gf
    rw [b, c]
    dsimp only [P]
    ring
  have p0 : constantCoeff P = -16 := by norm_num [P, h0, v0, map_ofNat]
  have h := recu 6 (by decide)
  norm_num [fac, coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, p0] at h
