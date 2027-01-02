import OMAReductions.R_oeis_a007497_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 668.
-/

namespace OMA.R_oeis_a007497_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 334 < n → n ≤ 668 → ∃ x y : ℕ, OMA.S_oeis_a007497.a n = x * y ∧ Nat.Coprime x y ∧
      (9 ∣ ArithmeticFunction.sigma 1 x ∨
        (3 ∣ ArithmeticFunction.sigma 1 x ∧ 3 ∣ ArithmeticFunction.sigma 1 y))

def H2 : Prop :=
  ∀ n : ℕ, 668 < n → ∃ x y : ℕ, OMA.S_oeis_a007497.a n = x * y ∧ Nat.Coprime x y ∧
      (9 ∣ ArithmeticFunction.sigma 1 x ∨
        (3 ∣ ArithmeticFunction.sigma 1 x ∧ 3 ∣ ArithmeticFunction.sigma 1 y))

theorem main : H1 → H2 → OMA.R_oeis_a007497_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 668
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007497_R2_H2_R1_H2_R1_H2_R1
