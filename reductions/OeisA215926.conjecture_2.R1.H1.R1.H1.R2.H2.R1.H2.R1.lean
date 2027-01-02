import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1

/-!
Refine H2 at b = 600.
-/

namespace OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b : ℕ, 300 < b → b ≤ 600 → Odd b → 257 ≤ b → (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p^e) →
    (∀ r : ℕ, r.Prime → r ∣ b → r ∣ σ 1 (b^2 / r ^ (b^2).factorization r) + 1) →
    σ 1 (b^2)+1 = 2*b^2 → ∀ q : ℕ, q.Prime → 2^((b^2).log2+1) < q → 2*b^2 ≤ q

def H2 : Prop :=
  ∀ b : ℕ, 600 < b → Odd b → 257 ≤ b → (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p^e) →
    (∀ r : ℕ, r.Prime → r ∣ b → r ∣ σ 1 (b^2 / r ^ (b^2).factorization r) + 1) →
    σ 1 (b^2)+1 = 2*b^2 → ∀ q : ℕ, q.Prime → 2^((b^2).log2+1) < q → 2*b^2 ≤ q

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 600
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1_H2_R1
