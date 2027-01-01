import OMAStatements.S_oeis_a131135_c2

open PowerSeries OMA.S_oeis_a131135_c2

noncomputable section
private def G (t : ℚ) : PowerSeries ℚ := mk fun i => t ^ i

private theorem geom (t : ℚ) : G t * (C t * X - 1) = -1 := by
  rw [mul_sub, ← mul_assoc, mul_comm (G t) (C t), mul_one]
  ext i
  cases i with
  | zero => simp [G]
  | succ i => simp [G, pow_succ, mul_comm]

private theorem logder (f : PowerSeries ℚ) (hf : constantCoeff f = 1) :
    derivative ℚ (logOf f) * f = derivative ℚ f := by
  have hs : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero (by rw [map_sub, map_one, ← constantCoeff_eq, hf, sub_self])
  have dl : derivative ℚ (log ℚ) * (1 + X) = 1 := by
    have e : derivative ℚ (log ℚ) = G (-1) := by
      rw [deriv_log]
      ext i
      simp [G]
    have g := geom (-1)
    rw [map_neg, map_one, neg_one_mul] at g
    rw [e]
    linear_combination -g
  have h := congrArg (substAlgHom hs (R := ℚ)) dl
  rw [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom, show (1 : PowerSeries ℚ) + (f - 1) = f by ring] at h
  rw [logOf_eq, derivative_subst (hg := hs), map_sub, derivative_one, sub_zero,
    mul_right_comm, h, one_mul]

private theorem formula (t : ℚ) (i : ℕ) :
    coeff (i+1) (logOf (F t)) = (1 - t ^ (i+1)) / (↑(i+1 : ℕ) : ℚ) := by
  have hb : F t * (X - 1) = C t * X - 1 := by
    unfold F
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have hf := congrArg constantCoeff hb
  simp at hf
  have hd := congrArg (derivative ℚ) hb
  simp only [Derivation.leibniz, map_sub, derivative_one, derivative_X, derivative_C,
    smul_eq_mul, sub_zero, mul_one, mul_zero, add_zero] at hd
  rw [← logder _ hf, mul_comm (X - 1), mul_assoc, hb] at hd
  have g := geom 1
  rw [map_one, one_mul] at g
  have hF : G 1 * (C t * X - 1) = -F t := by
    rw [← hb, mul_left_comm, g, mul_neg_one]
  have he : derivative ℚ (logOf (F t)) = G 1 - C t * G t := by
    apply mul_right_cancel₀ (show (C t * X - 1 : PowerSeries ℚ) ≠ 0 from
      fun h => by simpa using congrArg constantCoeff h)
    rw [sub_mul, hF, mul_assoc, geom]
    linear_combination hd
  have hc := congrArg (coeff i) he
  rw [coeff_derivative, map_sub, coeff_C_mul] at hc
  simp only [G, coeff_mk, one_pow] at hc
  apply (eq_div_iff (by positivity)).2
  rw [pow_succ]
  simpa [mul_comm] using hc

theorem OMA.solution : type_of% @OMA.S_oeis_a131135_c2.main := by
  intro n hn
  have h : ∀ t : ℚ, coeff n (logOf (F t)) = (1 - t ^ n) / n := by
    cases n with
    | zero => omega
    | succ i => exact fun t => formula t i
  have ha : a n = ((1 - 1 / 2 ^ n : ℚ) / n).den := by
    unfold a
    rw [h, div_pow, one_pow]
  refine ⟨h, ha, ?_⟩
  have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hc : Nat.Coprime (2 ^ n) (2 ^ n - 1) :=
    (Nat.coprime_self_sub_right hp).2 (Nat.coprime_one_right _)
  have he : (1 - 1 / 2 ^ n : ℚ) / n =
      Rat.divInt (↑(2 ^ n - 1 : ℕ)) (↑(2 ^ n * n : ℕ)) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hp]
    push_cast
    field_simp
  rw [ha, he, Rat.den_divInt, if_neg (by positivity), Int.gcd, Int.natAbs_natCast,
    Int.natAbs_natCast, hc.gcd_mul_left_cancel, Nat.gcd_comm n]
