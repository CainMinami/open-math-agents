import OMAStatements.S_oeis_a110322

-- Credit: @vavo. Uses Martin Clever's inhomogeneous recurrence recorded in A110322.

open OMA.S_oeis_a110322 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a110322.main := by
  let G : PowerSeries ℚ := (1 * W + 0) * (1 - X - 2 * X ^ 2)⁻¹
  have hW : W = exp ℚ := X_subst _
  have hG : (1 - X - 2 * X ^ 2 : PowerSeries ℚ) * G = exp ℚ := by
    simp only [G, one_mul, add_zero, hW]
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Subtract consecutive factorial-weighted coefficients to cancel exp(X).
  have e (m : ℕ) := congrArg (coeff (m+2)) hG
  simp [sub_mul,mul_assoc,← map_ofNat C,pow_succ,coeff_exp, -one_div] at e
  have t (m : ℕ) := (eq_div_iff (by positivity : ((m+2).factorial : ℚ) ≠ 0)).mp (e m)
  have h := t (k+1)
  have g := t k
  simp only [Nat.reduceSubDiff,Nat.add_sub_cancel,a,Nat.factorial_succ] at h g ⊢
  dsimp only [G] at h g
  push_cast at h g ⊢
  linear_combination h - g
