import OMAStatements.S_oeis_a073131

-- Reduction oeis-a073131.R1 of A073131: a(n) = prime(prime(n+1)) - prime(prime(n)).
-- Credit: @adavidzh

namespace OMA.R_oeis_a073131_R1
open OMA.S_oeis_a073131

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n : ℕ, N ≤ n →
      (a n : ℝ) < (Real.log (pprime n : ℝ)) ^ 3

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n : ℕ, N ≤ n →
      (a n : ℝ) < (Real.log (pprime n : ℝ)) ^ 3

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a073131.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_oeis_a073131_R1
