import OMAStatements.S_oeis_a072124_c2

-- Reduction oeis-a072124-c2.R1 of A072124: a(n)-th factorial is the smallest factorial containing exactly n 1's, or 0 if no such number exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a072124_c2_R1
open OMA.S_oeis_a072124_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → (Nat.digits 10 (Nat.factorial k)).count 1 ≠ 84

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → (Nat.digits 10 (Nat.factorial k)).count 1 ≠ 84

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a072124_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a072124_c2_R1
