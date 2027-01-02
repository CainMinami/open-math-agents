import OMAStatements.S_oeis_a349179_c2

-- Reduction oeis-a349179-c2.R1 of A349179: Numbers with a record number of nonempty subsets of divisors whose harmonic mean is an integer (A339665).
-- Credit: @adavidzh

namespace OMA.R_oeis_a349179_c2_R1
open OMA.S_oeis_a349179_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 9 ≤ n → Nat.nth IsRecord (n - 1) = Nat.nth HighlyComposite (n - 3)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 9 ≤ n → Nat.nth IsRecord (n - 1) = Nat.nth HighlyComposite (n - 3)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a349179_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a349179_c2_R1
