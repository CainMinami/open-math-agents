import OMAStatements.S_oeis_a343883_c2

-- Reduction oeis-a343883-c2.R1 of A343883: Numbers k such that A023896(k) is a multiple of A340179(k).
-- Credit: @adavidzh

namespace OMA.R_oeis_a343883_c2_R1
open OMA.S_oeis_a343883_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k →
      (remainderSum k ∣ totativeSum k ↔
        k ∈ ({3, 4, 6, 8, 10, 16, 30, 54} : Finset ℕ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k →
      (remainderSum k ∣ totativeSum k ↔
        k ∈ ({3, 4, 6, 8, 10, 16, 30, 54} : Finset ℕ))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a343883_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a343883_c2_R1
