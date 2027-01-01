import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2

-- Affine step calculation adapted from Erdos1135.erdos_1135.R1.H1.R2.H1.
-- When x is even, parity depends only on c.
private theorem step (x q c : ℕ) (hx : x % 2 = 0) :
    CollatzConjecture.collatzStep (x * q + c) =
      if c % 2 = 0 then x / 2 * q + c / 2 else 3 * x * q + (3 * c + 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
  simp only [CollatzConjecture.collatzStep, Nat.even_iff, Nat.mul_div_cancel_left _ two_pos, mul_assoc]
  generalize y * q = t
  split_ifs <;> omega

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2.H3 := by
  intro n _ _ _ h
  have e := Nat.div_add_mod n 8192
  generalize n / 8192 = q at e
  generalize n % 8192 = r at e h
  subst e
  fin_cases h <;> exact ⟨21, by simp [Function.iterate_succ_apply', step]; omega⟩
