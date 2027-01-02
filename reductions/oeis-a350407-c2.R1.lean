import OMAStatements.S_oeis_a350407_c2

-- Reduction oeis-a350407-c2.R1 of A350407: a(n) = [x^n] 1/(1 + x + x^2 + x^3 + x^4)^n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a350407_c2_R1
open OMA.S_oeis_a350407_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n r p : ℕ), n % 2 = 0 → 1 ≤ n → 1 ≤ r → p.Prime → 3 ≤ p → p ≠ 5 →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)]

/-- Second half. -/
def H2 : Prop :=
  ∀ (n r p : ℕ), n % 2 ≠ 0 → 1 ≤ n → 1 ≤ r → p.Prime → 3 ≤ p → p ≠ 5 →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)]

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a350407_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n r p
  by_cases hc : n % 2 = 0
  · exact @h1 n r p hc
  · exact @h2 n r p hc

end OMA.R_oeis_a350407_c2_R1
