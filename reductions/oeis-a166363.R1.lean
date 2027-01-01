import OMAStatements.S_oeis_a166363

-- Reduction oeis-a166363.R1 of A166363: Number of primes in the half-open interval (n*(log(n))^2..(n+1)*(log(n+1))^2].
-- Credit: @adavidzh

namespace OMA.R_oeis_a166363_R1
open OMA.S_oeis_a166363

/-- First half. -/
def H1 : Prop :=
  ∀ (p q : ℕ), p % 2 = 0 → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    (q : ℝ) - p ≤ (Real.log p / Real.log 2) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (p q : ℕ), p % 2 ≠ 0 → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    (q : ℝ) - p ≤ (Real.log p / Real.log 2) ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a166363.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p q
  by_cases hc : p % 2 = 0
  · exact @h1 p q hc
  · exact @h2 p q hc

end OMA.R_oeis_a166363_R1
