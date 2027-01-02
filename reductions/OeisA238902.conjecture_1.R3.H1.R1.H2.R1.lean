import OMAReductions.R_OeisA238902_conjecture_1_R3_H1_R1

/-!
Refine H2 at n = 65536.
-/

namespace OMA.R_OeisA238902_conjecture_1_R3_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 32768 < n → n ≤ 65536 → n < 65536 → 0 < OeisA238902.a n

def H2 : Prop :=
  ∀ n : ℕ, 65536 < n → n < 65536 → 0 < OeisA238902.a n

theorem main : H1 → H2 → OMA.R_OeisA238902_conjecture_1_R3_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 65536
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA238902_conjecture_1_R3_H1_R1_H2_R1
