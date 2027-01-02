import OMAReductions.R_OeisA234246_conjecture_2_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_OeisA234246_conjecture_2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → OeisA234246.a n = 1 → n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → OeisA234246.a n = 1 → n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA234246_conjecture_2_R1_H2_R1_H2_R1
