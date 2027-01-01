import OMAStatements.S_oeis_a251964

-- Reduction oeis-a251964.R1 of A251964: For a prime p, denote by s(p,k) the odd part of the digital sum of p^k. Let k1 be the smallest k such that s(p,k) is divisible by 
-- Credit: @adavidzh

namespace OMA.R_oeis_a251964_R1
open OMA.S_oeis_a251964

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → ∃ k : ℕ, 1 ≤ k ∧ 5 ∣ s p k

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → ∃ k : ℕ, 1 ≤ k ∧ 5 ∣ s p k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a251964.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a251964_R1
