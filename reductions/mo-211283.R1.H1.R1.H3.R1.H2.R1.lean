import OMAReductions.R_mo_211283_R1_H1_R1_H3_R1

/-!
Refine H2 at b = 600.
-/

namespace OMA.R_mo_211283_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ b : ℕ, 300 < b → b ≤ 600 → (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 46 →
    Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

def H2 : Prop :=
  ∀ b : ℕ, 600 < b → (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 46 →
    Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

theorem main : H1 → H2 → OMA.R_mo_211283_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 600
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_mo_211283_R1_H1_R1_H3_R1_H2_R1
