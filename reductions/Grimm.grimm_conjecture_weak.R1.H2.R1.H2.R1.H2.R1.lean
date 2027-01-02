import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1

/-!
Refine H2 at j = 600.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, 300 < j → j ≤ 600 → 9 ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j →
    (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 ≤
      (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5

def H2 : Prop :=
  ∀ j : ℕ, 600 < j → 9 ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j →
    (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 ≤
      (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 600
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H2_R1
