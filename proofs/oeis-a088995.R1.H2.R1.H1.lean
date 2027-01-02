import OMAReductions.R_oeis_a088995_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a088995_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a088995_R1_H2_R1.H1
  intro n
  let a := Nat.sqrt (10^(2*n+1))
  have h1 : a * a ≤ 10^(2*n+1) := Nat.sqrt_le (10^(2*n+1))
  have h2 : 10^(2*n+1) < (a + 1) * (a + 1) := Nat.lt_succ_sqrt (10^(2*n+1))
  have h1r : (a : ℝ) * (a : ℝ) ≤ (10 : ℝ)^(2*n+1) := by exact_mod_cast h1
  have h2r : (10 : ℝ)^(2*n+1) < ((a : ℝ) + 1) * ((a : ℝ) + 1) := by exact_mod_cast h2
  have hS2 : (10^n * Real.sqrt 10)^2 = (10 : ℝ)^(2*n+1) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm n 2, ← pow_succ]
  rw [pow_two] at hS2
  have hS_nonneg : 0 ≤ 10^n * Real.sqrt 10 :=
    mul_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg 10)
  have ha_nonneg : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have h_left : (a : ℝ) ≤ 10^n * Real.sqrt 10 := by
    by_contra h_not
    push_neg at h_not
    nlinarith
  have h_right : 10^n * Real.sqrt 10 < (a : ℝ) + 1 := by
    by_contra h_not
    push_neg at h_not
    nlinarith
  exact ⟨h_left, h_right⟩
