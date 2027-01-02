import OMAReductions.R_oeis_a342348_R1_H1_R1

/-!
Refine H2 at m = 22000.
-/

namespace OMA.R_oeis_a342348_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 11000 < m → m ≤ 22000 → m % 2 = 0 →
    ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3

def H2 : Prop :=
  ∀ m : ℕ, 22000 < m → m % 2 = 0 →
    ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3

theorem main : H1 → H2 → OMA.R_oeis_a342348_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 22000
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a342348_R1_H1_R1_H2_R1
