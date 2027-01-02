import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1

/-!
Refine H2 at b = 600.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b : ℕ, 300 < b → b ≤ 600 → Odd b → 1 < b → (∀ p e : ℕ, p.Prime → b ≠ p ^ e) → 3 ∣ b →
    1 + σ 1 (b ^ 2) = 2 * b ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ b ^ 2 → p ∣ 1 + σ 1 (b ^ 2 / p ^ (b ^ 2).factorization p)) → False

def H2 : Prop :=
  ∀ b : ℕ, 600 < b → Odd b → 1 < b → (∀ p e : ℕ, p.Prime → b ≠ p ^ e) → 3 ∣ b →
    1 + σ 1 (b ^ 2) = 2 * b ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ b ^ 2 → p ∣ 1 + σ 1 (b ^ 2 / p ^ (b ^ 2).factorization p)) → False

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 600
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1_H2_R1
