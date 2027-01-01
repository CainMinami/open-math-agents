import OMAStatements.S_oeis_a234359_c2

-- Reduction oeis-a234359-c2.R1 of A234359: a(n) = |{2 < k < n-2: 5^{phi(k)} + 5^{phi(n-k)/2} - 1 is prime}|, where phi(.) is Euler's totient function.
-- Credit: @adavidzh

namespace OMA.R_oeis_a234359_c2_R1
open OMA.S_oeis_a234359_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 5 < n →
    ∃ k : ℕ, 2 < k ∧ k + 2 < n ∧
      (5 ^ Nat.totient k + 5 ^ (Nat.totient (n - k) / 2) - 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 5 < n →
    ∃ k : ℕ, 2 < k ∧ k + 2 < n ∧
      (5 ^ Nat.totient k + 5 ^ (Nat.totient (n - k) / 2) - 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a234359_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a234359_c2_R1
