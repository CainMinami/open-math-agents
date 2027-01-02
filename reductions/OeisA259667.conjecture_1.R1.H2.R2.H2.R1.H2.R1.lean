import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1

/-!
Refine H2 at j = 600.
-/

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, 300 < j → j ≤ 600 → j ≠ 0 → j ≠ 2 → ∃ n : ℕ,
    j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3

def H2 : Prop :=
  ∀ j : ℕ, 600 < j → j ≠ 0 → j ≠ 2 → ∃ n : ℕ,
    j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 600
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H2_R1
