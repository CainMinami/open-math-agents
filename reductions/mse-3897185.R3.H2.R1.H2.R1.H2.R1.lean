import OMAReductions.R_mse_3897185_R3_H2_R1_H2_R1

/-!
Refine H2 at n = 1624.
-/

namespace OMA.R_mse_3897185_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 812 < n → n ≤ 1624 → n % 3 ≠ 2 → ¬ IsPrimePow (n + 1) →
    (∀ y r : ℕ, 1 < r → Odd r → r ∣ n → y ^ r ≠ n) →
    (∀ b : ℕ, n ≠ 4 * b ^ 4) → ¬ Nat.Prime ((n - 1)^n + n)

def H2 : Prop :=
  ∀ n : ℕ, 1624 < n → n % 3 ≠ 2 → ¬ IsPrimePow (n + 1) →
    (∀ y r : ℕ, 1 < r → Odd r → r ∣ n → y ^ r ≠ n) →
    (∀ b : ℕ, n ≠ 4 * b ^ 4) → ¬ Nat.Prime ((n - 1)^n + n)

theorem main : H1 → H2 → OMA.R_mse_3897185_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1624
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mse_3897185_R3_H2_R1_H2_R1_H2_R1
