import OMAStatements.S_oeis_a230362

-- Reduction oeis-a230362.R1 of A230362: Least prime p with 2*p^2 - 1 and 2*(n-p)^2 -1 both prime, or 0 if such a prime p does not exist.
-- Credit: @adavidzh

namespace OMA.R_oeis_a230362_R1
open OMA.S_oeis_a230362

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → n ∉ ({1, 2, 3, 232, 1478, 6457} : Finset ℕ) →
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log n ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * Int.natAbs ((n : ℤ) - p) ^ 2 - 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → n ∉ ({1, 2, 3, 232, 1478, 6457} : Finset ℕ) →
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log n ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * Int.natAbs ((n : ℤ) - p) ^ 2 - 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a230362.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a230362_R1
