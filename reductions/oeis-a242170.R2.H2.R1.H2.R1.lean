import OMAReductions.R_oeis_a242170_R2_H2_R1

/-!
Refine H2 at n = 604.
-/

namespace OMA.R_oeis_a242170_R2_H2_R1_H2_R1

open OMA.S_oeis_a242170 Finset Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 604 → ∀ D : ℕ → ℕ, D 0 = 1 → D 1 = 2*n - 1 →
    (∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j) →
    ∀ d : ℕ, Squarefree d → d.Coprime (2*n).factorial →
      d ∣ ∏ j ∈ Icc 2 (n-4), Nat.gcd (centralTrinomial (n-1-j)) (D j) →
      d^2 ≤ 2^n

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → ∀ D : ℕ → ℕ, D 0 = 1 → D 1 = 2*n - 1 →
    (∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j) →
    ∀ d : ℕ, Squarefree d → d.Coprime (2*n).factorial →
      d ∣ ∏ j ∈ Icc 2 (n-4), Nat.gcd (centralTrinomial (n-1-j)) (D j) →
      d^2 ≤ 2^n

theorem main : H1 → H2 → OMA.R_oeis_a242170_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 604
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a242170_R2_H2_R1_H2_R1
