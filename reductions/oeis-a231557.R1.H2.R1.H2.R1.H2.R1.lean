import OMAReductions.R_oeis_a231557_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1000.
-/

namespace OMA.R_oeis_a231557_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 500 < m → m ≤ 1000 → m % 2 = 1 → ¬ m.Prime → ¬ (m + 10).Prime → ∃ j : ℕ, 2 ≤ j ∧ 2 * j + 4 < m ∧ (m + 2 * (2 * 4 ^ j - (j + 2))).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1000 < m → m % 2 = 1 → ¬ m.Prime → ¬ (m + 10).Prime → ∃ j : ℕ, 2 ≤ j ∧ 2 * j + 4 < m ∧ (m + 2 * (2 * 4 ^ j - (j + 2))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a231557_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1000
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a231557_R1_H2_R1_H2_R1_H2_R1
