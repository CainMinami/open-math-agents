import OMAReductions.R_OeisA228552_conjecture_R3_H1_R1

/-!
Refine H2 at m = 616.
-/

namespace OMA.R_OeisA228552_conjecture_R3_H1_R1_H2_R1

open scoped BigOperators Matrix

def H1 : Prop :=
  ∀ m : ℕ, 308 < m → m ≤ 616 → ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 3) then 1 else 0) = 0

def H2 : Prop :=
  ∀ m : ℕ, 616 < m → ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 3) then 1 else 0) = 0

theorem main : H1 → H2 → OMA.R_OeisA228552_conjecture_R3_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 616
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA228552_conjecture_R3_H1_R1_H2_R1
