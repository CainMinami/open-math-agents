import OMAStatements.S_oeis_a214280_c2

-- Reduction oeis-a214280-c2.R1 of A214280: Total number of primes which can be reached via Cunningham chains, starting with prime(n), not counting this starting prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a214280_c2_R1
open OMA.S_oeis_a214280_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (M : ℕ), M % 2 = 0 → ∃ p : ℕ, p.Prime ∧ ∃ s : Finset ℕ,
    M < s.card ∧ ∀ q ∈ s, Descendant p q

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : ℕ), M % 2 ≠ 0 → ∃ p : ℕ, p.Prime ∧ ∃ s : Finset ℕ,
    M < s.card ∧ ∀ q ∈ s, Descendant p q

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a214280_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M
  by_cases hc : M % 2 = 0
  · exact @h1 M hc
  · exact @h2 M hc

end OMA.R_oeis_a214280_c2_R1
