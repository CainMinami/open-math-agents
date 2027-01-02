import OMAStatements.S_oeis_a204904_c2

-- Reduction oeis-a204904-c2.R1 of A204904: p(n)-q(n), where (p(n), q(n)) is the least pair of odd primes for which n divides p(n)-q(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a204904_c2_R1
open OMA.S_oeis_a204904_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ p q : ℕ,
    eligible n p q ∧
    (∀ p' q' : ℕ, eligible n p' q' → p < p' ∨ (p = p' ∧ q ≤ q')) ∧
    p - q = Nat.lcm 2 n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ p q : ℕ,
    eligible n p q ∧
    (∀ p' q' : ℕ, eligible n p' q' → p < p' ∨ (p = p' ∧ q ≤ q')) ∧
    p - q = Nat.lcm 2 n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a204904_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a204904_c2_R1
