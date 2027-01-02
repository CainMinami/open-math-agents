import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1_H2_R1

open LychrelNumbers
open Function

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → 11 ∣ n → IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n))

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → 11 ∣ n → IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n))

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1_H2_R1
