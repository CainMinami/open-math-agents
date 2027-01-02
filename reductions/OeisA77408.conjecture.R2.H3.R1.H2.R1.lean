import OMAReductions.R_OeisA77408_conjecture_R2_H3_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_OeisA77408_conjecture_R2_H3_R1_H2_R1

open OeisA77408

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → (Nat.digits 3 (a (n + 1))).length = (Nat.digits 3 (a n)).length →
    ∃ i < (Nat.digits 3 (a n)).length,
      3 ≤ (Nat.digits 3 (a n)).getD i 0 + (Nat.digits 3 (a n)).reverse.getD i 0

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (Nat.digits 3 (a (n + 1))).length = (Nat.digits 3 (a n)).length →
    ∃ i < (Nat.digits 3 (a n)).length,
      3 ≤ (Nat.digits 3 (a n)).getD i 0 + (Nat.digits 3 (a n)).reverse.getD i 0

theorem main : H1 → H2 → OMA.R_OeisA77408_conjecture_R2_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA77408_conjecture_R2_H3_R1_H2_R1
