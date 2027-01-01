import OMAStatements.S_oeis_a134143_c2

-- Reduction oeis-a134143-c2.R1 of A134143: Let T(n) = (p, p+2) denote the n-th pair of twin primes. Let S(n) = 2p+2 (see A054735). Then a(n) = number of ways of writing S(n)
-- Credit: @adavidzh

namespace OMA.R_oeis_a134143_c2_R1
open OMA.S_oeis_a134143_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → (p + 2).Prime → 11 ≤ p →
    ∃ q r : ℕ, q.Prime ∧ (q + 2).Prime ∧ r.Prime ∧ (r + 2).Prime ∧
      p + (p + 2) = (q + (q + 2)) + (r + (r + 2))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → (p + 2).Prime → 11 ≤ p →
    ∃ q r : ℕ, q.Prime ∧ (q + 2).Prime ∧ r.Prime ∧ (r + 2).Prime ∧
      p + (p + 2) = (q + (q + 2)) + (r + (r + 2))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a134143_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a134143_c2_R1
