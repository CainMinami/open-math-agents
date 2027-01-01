import OMAStatements.S_oeis_a224197_c2

-- Reduction oeis-a224197-c2.R1 of A224197: Least b > pn^2 such that [p1^2,p2^2,...,pn^2] in base b is prime, where p_j denotes the j-th prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a224197_c2_R1
open OMA.S_oeis_a224197_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (k n : ℕ), k % 2 = 0 → 1 ≤ k → 2 ≤ n → ∀ a : ℕ → ℕ,
    0 < a 1 → (∀ i : ℕ, 1 ≤ i → i < n → a i < a (i + 1)) → (a n).Prime →
      Set.Infinite {b : ℕ | a n ^ k < b ∧ (val k n a b).Prime}

/-- Second half. -/
def H2 : Prop :=
  ∀ (k n : ℕ), k % 2 ≠ 0 → 1 ≤ k → 2 ≤ n → ∀ a : ℕ → ℕ,
    0 < a 1 → (∀ i : ℕ, 1 ≤ i → i < n → a i < a (i + 1)) → (a n).Prime →
      Set.Infinite {b : ℕ | a n ^ k < b ∧ (val k n a b).Prime}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a224197_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k n
  by_cases hc : k % 2 = 0
  · exact @h1 k n hc
  · exact @h2 k n hc

end OMA.R_oeis_a224197_c2_R1
