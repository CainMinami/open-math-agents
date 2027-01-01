import OMAStatements.S_oeis_a395095

-- Reduction oeis-a395095.R1 of A395095: Indices of records in A295741(n) = min {d > 0 | primorial(n)/d + d is a prime}.
-- Credit: @adavidzh

namespace OMA.R_oeis_a395095_R1
open OMA.S_oeis_a395095

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ d : ℕ, 0 < d ∧ d ∣ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i ∧
      (d + (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) / d).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ d : ℕ, 0 < d ∧ d ∣ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i ∧
      (d + (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) / d).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a395095.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a395095_R1
