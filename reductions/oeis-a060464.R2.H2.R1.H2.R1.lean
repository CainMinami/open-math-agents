import OMAReductions.R_oeis_a060464_R2_H2_R1

/-!
Refine H2 at n = 748.
-/

namespace OMA.R_oeis_a060464_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 374 < n → n ≤ 748 → (n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 7 ∨ n % 9 = 8) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 748 < n → (n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 7 ∨ n % 9 = 8) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a060464_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 748
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a060464_R2_H2_R1_H2_R1
