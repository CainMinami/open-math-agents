import OMAReductions.R_oeis_a002620_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (2000600, 4001200] at m = 3000900.
-/

namespace OMA.R_oeis_a002620_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 2000600 < m → m ≤ 3000900 → m % 2 = 0 →
    ∃ p : ℕ, p.Prime ∧ m * m + m < p ∧ p < (m + 1) * (m + 1)

def H2 : Prop :=
  ∀ m : ℕ, 3000900 < m → m ≤ 4001200 → m % 2 = 0 →
    ∃ p : ℕ, p.Prime ∧ m * m + m < p ∧ p < (m + 1) * (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a002620_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 3000900
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a002620_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
