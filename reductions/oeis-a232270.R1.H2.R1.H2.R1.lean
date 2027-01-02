import OMAReductions.R_oeis_a232270_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a232270_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → _root_.OMA.S_oeis_a232270.a n = 1 → (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 29 ∨ n = 70 ∨ n = 105)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → _root_.OMA.S_oeis_a232270.a n = 1 → (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 29 ∨ n = 70 ∨ n = 105)

theorem main : H1 → H2 → OMA.R_oeis_a232270_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a232270_R1_H2_R1_H2_R1
