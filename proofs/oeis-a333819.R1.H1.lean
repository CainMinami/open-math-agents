import OMAReductions.R_oeis_a333819_R1

-- Credit: @mattbromage
theorem OMA.solution : OMA.R_oeis_a333819_R1.H1 := by
  intro a ha
  rcases Nat.even_or_odd a with he | ho
  · exact ⟨2 * a, by positivity, Nat.totient_two_mul_of_even he⟩
  · refine ⟨2 * (2 * a), by positivity, ?_⟩
    rw [Nat.totient_two_mul_of_even (even_two_mul a), Nat.totient_two_mul_of_odd ho]
