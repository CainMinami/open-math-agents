import OMAReductions.R_mo_496788_R1_H1_R1

/-!
Refine H2 at B = 622.
-/

namespace OMA.R_mo_496788_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, 311 < B → B ≤ 622 → Even B → ∃ r p : ℕ, r.Prime ∧ B < p ∧ p.Prime ∧ p ≠ r ∧
    p ∣ (2 ^ r - 1).totient ∧ ¬ p ^ 2 ∣ (2 ^ r - 1).totient

def H2 : Prop :=
  ∀ B : ℕ, 622 < B → Even B → ∃ r p : ℕ, r.Prime ∧ B < p ∧ p.Prime ∧ p ≠ r ∧
    p ∣ (2 ^ r - 1).totient ∧ ¬ p ^ 2 ∣ (2 ^ r - 1).totient

theorem main : H1 → H2 → OMA.R_mo_496788_R1_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 622
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_mo_496788_R1_H1_R1_H2_R1
