import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1

/-!
Refine H2 at x = 668.
-/

namespace OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 334 < x → x ≤ 668 → x % 2 = 0 →
    ∃ y : ℕ, x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y

def H2 : Prop :=
  ∀ x : ℕ, 668 < x → x % 2 = 0 →
    ∃ y : ℕ, x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 668
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1_H2_R1
