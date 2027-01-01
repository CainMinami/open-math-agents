import OMAReductions.R_OeisA80326_conjecture_R1_H2_R1_H2_R1

/-!
Refine H2 at M = 12000.
-/

namespace OMA.R_OeisA80326_conjecture_R1_H2_R1_H2_R1_H2_R1

open OeisA80326

def H1 : Prop :=
  ∀ M : ℕ, 6000 < M → M ≤ 12000 → ∃ n : ℕ, M < n ∧
    ∀ p : ℕ, p.Prime → p ≤ min (n / 6) (n / (Nat.log 16 n + 1)) → p ∣ a n

def H2 : Prop :=
  ∀ M : ℕ, 12000 < M → ∃ n : ℕ, M < n ∧
    ∀ p : ℕ, p.Prime → p ≤ min (n / 6) (n / (Nat.log 16 n + 1)) → p ∣ a n

theorem main : H1 → H2 → OMA.R_OeisA80326_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hlo
  by_cases h : M ≤ 12000
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_OeisA80326_conjecture_R1_H2_R1_H2_R1_H2_R1
