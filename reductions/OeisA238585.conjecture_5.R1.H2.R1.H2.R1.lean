import OMAReductions.R_OeisA238585_conjecture_5_R1_H2_R1

/-!
Refine H2 at n = 22000.
-/

namespace OMA.R_OeisA238585_conjecture_5_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 11000 < n → n ≤ 22000 → n ≠ 18 →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (n - 1) ^ 2 - 1)

def H2 : Prop :=
  ∀ n : ℕ, 22000 < n → n ≠ 18 →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (n - 1) ^ 2 - 1)

theorem main : H1 → H2 → OMA.R_OeisA238585_conjecture_5_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 22000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA238585_conjecture_5_R1_H2_R1_H2_R1
