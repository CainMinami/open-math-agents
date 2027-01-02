import OMAStatements.S_oeis_a389793

-- Reduction oeis-a389793.R1 of A389793: Least positive integer m such that n*(prime(m) + prime(m+1)) = prime(k) + prime(k+1) for some positive integer k.
-- Credit: @adavidzh

namespace OMA.R_oeis_a389793_R1
open OMA.S_oeis_a389793

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℚ), Nonempty (ℚ) → 0 < r → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧
    r = ((pr k + pr (k + 1) : ℕ) : ℚ) / ((pr m + pr (m + 1) : ℕ) : ℚ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℚ), ¬ Nonempty (ℚ) → 0 < r → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧
    r = ((pr k + pr (k + 1) : ℕ) : ℚ) / ((pr m + pr (m + 1) : ℕ) : ℚ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a389793.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : Nonempty (ℚ)
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_oeis_a389793_R1
