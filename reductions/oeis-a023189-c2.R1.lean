import OMAStatements.S_oeis_a023189_c2

-- Reduction oeis-a023189-c2.R1 of A023189: Conjecturally, number of infinitely recurring prime patterns of width 2n-1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a023189_c2_R1
open OMA.S_oeis_a023189_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∀ p : Finset ℕ,
    IsPattern (2 * n - 1) p → Admissible p →
      {a : ℕ | 2 ≤ a ∧ ∀ i < 2 * n - 1, (a + i).Prime ↔ i ∈ p}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∀ p : Finset ℕ,
    IsPattern (2 * n - 1) p → Admissible p →
      {a : ℕ | 2 ≤ a ∧ ∀ i < 2 * n - 1, (a + i).Prime ↔ i ∈ p}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a023189_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a023189_c2_R1
