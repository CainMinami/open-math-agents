import OMAReductions.R_oeis_a281980_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 800.
-/

namespace OMA.R_oeis_a281980_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281980

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 800 → (∀ j : ℕ, j^4 ≤ n →
      ¬ (∀ p ∈ (n-j^4).primeFactors, p % 4 = 3 → Even (padicValNat p (n-j^4)))) →
    (∀ j : ℕ, 36*j^4 ≤ n →
      ¬ (∀ p ∈ (n-36*j^4).primeFactors, p % 4 = 3 → Even (padicValNat p (n-36*j^4)))) →
    ∃ x k : ℕ, 6 ∣ k*(x+k) ∧
      let t := x^4 + (k*(x+k)/6)^2
      t ≤ n ∧ ∀ p ∈ (n-t).primeFactors, p % 4 = 3 → Even (padicValNat p (n-t))

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → (∀ j : ℕ, j^4 ≤ n →
      ¬ (∀ p ∈ (n-j^4).primeFactors, p % 4 = 3 → Even (padicValNat p (n-j^4)))) →
    (∀ j : ℕ, 36*j^4 ≤ n →
      ¬ (∀ p ∈ (n-36*j^4).primeFactors, p % 4 = 3 → Even (padicValNat p (n-36*j^4)))) →
    ∃ x k : ℕ, 6 ∣ k*(x+k) ∧
      let t := x^4 + (k*(x+k)/6)^2
      t ≤ n ∧ ∀ p ∈ (n-t).primeFactors, p % 4 = 3 → Even (padicValNat p (n-t))

theorem main : H1 → H2 → OMA.R_oeis_a281980_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 800
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a281980_R1_H2_R1_H2_R1_H2_R1
