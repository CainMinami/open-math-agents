import OMAStatements.S_oeis_a225768

-- Reduction oeis-a225768.R1 of A225768: Least k > 0 such that k^6 + n is prime, or 0 if k^6 + n is never prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a225768_R1
open OMA.S_oeis_a225768

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → Irreducible (Polynomial.X ^ 6 + Polynomial.C (n : ℚ)) →
      ∃ k : ℕ, 0 < k ∧ (k ^ 6 + n).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → Irreducible (Polynomial.X ^ 6 + Polynomial.C (n : ℚ)) →
      ∃ k : ℕ, 0 < k ∧ (k ^ 6 + n).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a225768.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a225768_R1
