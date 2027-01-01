import OMAReductions.R_oeis_a046927_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1700.
-/

namespace OMA.R_oeis_a046927_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 850 < n → n ≤ 1700 → Odd n →
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

def H2 : Prop :=
  ∀ n : ℕ, 1700 < n → Odd n →
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

theorem main : H1 → H2 → OMA.R_oeis_a046927_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1700
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a046927_R1_H2_R1_H2_R1_H2_R1_H2_R1
