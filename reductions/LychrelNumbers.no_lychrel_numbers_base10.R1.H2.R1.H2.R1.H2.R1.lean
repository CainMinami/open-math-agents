import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 992.
-/

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1_H2_R1

open LychrelNumbers

def H1 : Prop :=
  ∀ n : ℕ, 496 < n → n ≤ 992 → n ≠ 887 → lychrelStep n ≠ 887 →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

def H2 : Prop :=
  ∀ n : ℕ, 992 < n → n ≠ 887 → lychrelStep n ≠ 887 →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 992
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1_H2_R1
