import OMAReductions.R_oeis_a087942_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a087942_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → Even m → 10 ^ 12 ≤ m →
    (m : ℝ) / 2 ≤ ∑ a ∈ Finset.range (m + 1), Λ a * Λ (m - a)

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → Even m → 10 ^ 12 ≤ m →
    (m : ℝ) / 2 ≤ ∑ a ∈ Finset.range (m + 1), Λ a * Λ (m - a)

theorem main : H1 → H2 → OMA.R_oeis_a087942_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a087942_R1_H2_R1_H1_R1_H2_R1
