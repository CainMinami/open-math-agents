import OMAStatements.S_oeis_a177172

-- Adapted from the finite-difference proof of A177126, following
-- @science-prince's A177199 and the square method of @qitanda.
open OMA.S_oeis_a177172 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a177172.main := by
  let A := mk a
  let F := 1 + 9*X + X*(A*A) - A
  let B := 1 - X - 2*X*(1-X)*A
  let G : ℤ⟦X⟧ := 1 - 6*X - 27*X^2 + 76*X^3 - 44*X^4
  have q : F - X*F = 2*X^2 := by
    ext (_|_|_|n) <;>
      simp [←map_ofNat C,-eq_intCast,F,A,a,coeff_mul _ (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range] <;> ring
  have s : B*B = G := by
    unfold B G
    unfold F at q
    linear_combination 4*X*(1-X)*q
  have h : 2*G*d⁄dX ℤ B = d⁄dX ℤ G * B := by rw [←s];simp;ring
  have de : (X - 6*X^2 - 27*X^3 + 76*X^4 - 44*X^5)*d⁄dX ℤ A +
      (1 - 4*X + 5*X^2 - 6*X^3)*A = 1 + 16*X - 41*X^2 + 22*X^3 := by
    apply mul_left_cancel₀ (show ((4 : ℤ⟦X⟧)*(1-X)) ≠ 0 from fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    simp only [B,G,map_sub,map_add,derivative_pow,Derivation.map_one_eq_zero,derivative_X,
      Derivation.leibniz,smul_eq_mul,←map_ofNat C,derivative_C] at h
    norm_num at h
    linear_combination -h
  intro n hn
  by_cases hsmall : n < 5
  · interval_cases n <;> decide +kernel
  have z := congrArg (coeff n) de
  obtain ⟨k,rfl⟩ : ∃ k, n=k+5 := ⟨n-5,by omega⟩
  simp [A,←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_X_pow_mul',coeff_derivative,
    coeff_X_pow,-eq_intCast] at z ⊢
  linear_combination z
