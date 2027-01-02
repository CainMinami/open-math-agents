import OMAStatements.S_oeis_a085614_c2

open PowerSeries OMA.S_oeis_a085614_c2

private lemma inverse_eq :
    arches - C 3 * arches ^ 2 + C 2 * arches ^ 3 = X := by
  have hs : HasSubst arches := HasSubst.substInvOfIsUnit cubic _
  have h : subst arches cubic = X :=
    subst_substInvOfIsUnit_right cubic (by simp [cubic]) _
  rw [cubic, subst_add hs, subst_sub hs, subst_mul hs, subst_mul hs,
    subst_pow hs, subst_pow hs, subst_X hs, subst_C, subst_C] at h
  exact h


set_option maxHeartbeats 800000 in
private lemma ode (f : PowerSeries ℚ)
    (h : f - C 3 * f ^ 2 + C 2 * f ^ 3 = X) :
    (derivative ℚ) ((derivative ℚ) f) = C 108 * ((derivative ℚ) ((derivative ℚ) f) * X * X) + C 108 * ((derivative ℚ) f * X) - C 12 * f + C 6 := by
  have h₁ : (1 - C 6 * f + C 6 * f ^ 2) * (derivative ℚ) f = 1 := by
    have e := congrArg (derivative ℚ) h
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, derivative_C,
      derivative_pow, derivative_X] at e
    norm_num [map_ofNat] at e ⊢
    linear_combination e
  have h₂ : (1 - 6 * f + 6 * f ^ 2) * (derivative ℚ) ((derivative ℚ) f) +
      (12 * f - 6) * ((derivative ℚ) f) ^ 2 = 0 := by
    have e := congrArg (derivative ℚ) h₁
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, derivative_C,
      derivative_pow, derivative_one] at e
    norm_num [map_ofNat] at e
    linear_combination e
  norm_num [map_ofNat] at h₁
  have h₃ : (1 - 6 * f + 6 * f ^ 2) ^ 2 * (derivative ℚ) ((derivative ℚ) f) + (12 * f - 6) * (derivative ℚ) f = 0 := by
    linear_combination (1 - 6 * f + 6 * f ^ 2) * h₂ - (12 * f - 6) * (derivative ℚ) f * h₁
  rw [← h]
  norm_num [map_ofNat]
  linear_combination (1 + 12 * f - 12 * f ^ 2) * h₃ + (6 - 12 * f) * h₁

private lemma step (k : ℕ) :
    ((k : ℚ) + 3) * (k + 2 : ℚ) * a (k + 3) =
      12 * (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 2) * a (k + 1) := by
  have e := congrArg (coeff (k + 1)) (ode arches inverse_eq)
  simp only [map_add, map_sub, coeff_C_mul, coeff_succ_mul_X, coeff_derivative,
    coeff_C, Nat.succ_ne_zero, if_false, Nat.cast_add, Nat.cast_one] at e
  unfold a
  cases k <;> simp only [coeff_zero_mul_X, coeff_succ_mul_X, coeff_derivative, Nat.cast_zero, Nat.cast_succ] at e ⊢ <;> linear_combination e

theorem OMA.solution : type_of% @OMA.S_oeis_a085614_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 4 k]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega]
  have e := step (k + 1)
  push_cast at e
  linear_combination e + step k
