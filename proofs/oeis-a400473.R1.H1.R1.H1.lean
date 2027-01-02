import OMAReductions.R_oeis_a400473_R1_H1_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_oeis_a400473_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨1, ⟨by decide, ?_, Or.inl ?_⟩, ?_⟩
  · simp [OMA.S_oeis_a400473.primorial, OMA.S_oeis_a400473.primeAt,
      Nat.nth_prime_zero_eq_two]
  · simp [OMA.S_oeis_a400473.primorial, OMA.S_oeis_a400473.primeAt,
      Nat.nth_prime_zero_eq_two]
    decide
  · simp [OMA.S_oeis_a400473.primeAt, Nat.nth_prime_zero_eq_two]
