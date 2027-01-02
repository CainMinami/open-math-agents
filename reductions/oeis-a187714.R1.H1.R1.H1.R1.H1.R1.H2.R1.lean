import OMAReductions.R_oeis_a187714_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at u = 600.
-/

namespace OMA.R_oeis_a187714_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ u : ℕ, 300 < u → u ≤ 600 → u < 222808699 → (6 * u + 3) ^ 2 < 7148695169714208807 →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1) →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1) →
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1)

def H2 : Prop :=
  ∀ u : ℕ, 600 < u → u < 222808699 → (6 * u + 3) ^ 2 < 7148695169714208807 →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1) →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1) →
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1)

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 u hlo
  by_cases h : u ≤ 600
  · exact h1 u hlo h
  · exact h2 u (Nat.lt_of_not_ge h)

end OMA.R_oeis_a187714_R1_H1_R1_H1_R1_H1_R1_H2_R1
