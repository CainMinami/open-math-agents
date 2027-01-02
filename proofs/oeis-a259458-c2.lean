import OMAStatements.S_oeis_a259458_c2

open OMA.S_oeis_a259458_c2 Polynomial

private def cubic (m : ℚ) := m^2 * (m-1)^2 * (m-2) * (m-3) / 384

private theorem coefficients (m : ℕ) :
    (progressionProduct m).coeff 0 = m.factorial ∧
    (progressionProduct m).coeff 1 = (m.factorial : ℚ) * (m : ℚ) * (m-1 : ℚ) / 4 ∧
    (progressionProduct m).coeff 2 = (m.factorial : ℚ) * (m : ℚ) * (m-1 : ℚ) *
      (m-2 : ℚ) * (3*(m : ℚ)-1) / 96 ∧
    (progressionProduct m).coeff 3 = (m.factorial : ℚ) * cubic m := by
  induction m with
  | zero => norm_num [progressionProduct, cubic, coeff_one]
  | succ m ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    have step : progressionProduct (m+1) =
        progressionProduct m * C ((m : ℚ)+1) +
        progressionProduct m * C (((m : ℚ)+1)*m/2) * X := by
      rw [progressionProduct, Finset.prod_range_succ, mul_add, ← mul_assoc]
      rfl
    rw [step, Nat.factorial_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [coeff_add, coeff_mul_X_zero, coeff_mul_X, coeff_mul_C,
        h0, h1, h2, h3, Nat.cast_mul, Nat.cast_succ, cubic]
      ring

private theorem hyper (n : ℕ) :
    ((n+4).factorial : ℚ) * cubic ((n : ℚ)+4) * (rf 3 n * n.factorial) =
      18 * rf 5 n ^ 3 := by
  induction n with
  | zero => norm_num [rf, cubic, Nat.factorial]
  | succ n ih =>
    rw [Nat.succ_add, Nat.factorial_succ (n+4), Nat.factorial_succ n]
    simp only [rf, Finset.prod_range_succ, Nat.cast_mul, Nat.cast_succ,
      Nat.cast_add, Nat.cast_ofNat, cubic] at ih ⊢
    linear_combination ((n : ℚ)+5)^3 * ih

theorem OMA.solution : type_of% @OMA.S_oeis_a259458_c2.main := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, a, (coefficients (n+4)).2.2.2]
  apply (eq_div_iff (by
    have hp : 0 < rf 3 n := Finset.prod_pos fun i _ => by positivity
    positivity)).2
  push_cast
  exact hyper n
