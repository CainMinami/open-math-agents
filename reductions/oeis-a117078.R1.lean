import OMAStatements.S_oeis_a117078

-- Reduction oeis-a117078.R1 of A117078: a(n) is the smallest k such that prime(n+1) = prime(n) + (prime(n) mod k), or 0 if no such k exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a117078_R1
open OMA.S_oeis_a117078

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    (Real.log (prime n) < Real.sqrt ((prime (n + 1) : ℝ) - prime n) ↔
      prime n = 2 ∨ prime n = 3 ∨ prime n = 7)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    (Real.log (prime n) < Real.sqrt ((prime (n + 1) : ℝ) - prime n) ↔
      prime n = 2 ∨ prime n = 3 ∨ prime n = 7)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a117078.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a117078_R1
