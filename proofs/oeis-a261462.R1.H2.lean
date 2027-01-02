import OMAReductions.R_oeis_a261462_R1

-- Step oeis-a261462.R1.H2: hypothesis H2 of reduction oeis-a261462.R1
-- Credit: @thatoneguy006
-- H2 := ∀ (r : ℚ), ¬ Nonempty (ℚ) → 0 < r → ∃ m n : ℕ, Good m n ∧ r = (m : ℚ) / n

theorem OMA.solution : OMA.R_oeis_a261462_R1.H2 := by
  exact fun r h => (h ⟨r⟩).elim
