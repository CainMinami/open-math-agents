import OMAReductions.R_oeis_a327741_c2_R1

-- Step oeis-a327741-c2.R1.H2: hypothesis H2 of reduction oeis-a327741-c2.R1
-- Credit: @thatoneguy006
-- H2 := ∀ m N : ℕ, 1 < m → ∃ v > N, ∀ a : ℕ, Nat.Coprime ((a*v)^2 + 1) m

theorem OMA.solution : OMA.R_oeis_a327741_c2_R1.H2 := by
  intro m N hm
  have hv : N + 1 ≤ m * (N + 1) := by
    simpa using Nat.mul_le_mul_right (N + 1) (show 1 ≤ m by omega)
  refine ⟨m * (N + 1), hv, ?_⟩
  intro a
  have h : m ∣ (a * (m * (N + 1))) ^ 2 := by
    rw [pow_two]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right m (N + 1)) a) _
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  have hdiv := Nat.dvd_trans (Nat.gcd_dvd_right ((a * (m * (N + 1))) ^ 2 + 1) m) h
  simpa using Nat.dvd_sub (Nat.gcd_dvd_left _ _) hdiv
