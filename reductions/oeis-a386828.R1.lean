import OMAStatements.S_oeis_a386828

-- Reduction oeis-a386828.R1 of A386828: Least prime n < p <= 2*n^2 + 1 such that the polynomial Sum_{k=1..n} x^(n-k)/k^2 is irreducible modulo p, or 1 if such a prime p d
-- Credit: @adavidzh

namespace OMA.R_oeis_a386828_R1
open OMA.S_oeis_a386828

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n ^ 2 + 1 ∧
    Irreducible (∑ k ∈ Finset.Icc 1 n,
      Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Polynomial.X ^ (n - k))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n ^ 2 + 1 ∧
    Irreducible (∑ k ∈ Finset.Icc 1 n,
      Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Polynomial.X ^ (n - k))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a386828.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a386828_R1
