import OMAReductions.R_oeis_a060003_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a060003_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → (Odd n ∧ ¬ _root_.OMA.S_oeis_a060003.Rep n) →
      (n = 1 ∨ n = 3 ∨ n = 17 ∨ n = 137 ∨ n = 227 ∨ n = 977 ∨ n = 1187 ∨ n = 1493 ∨
      n = 5777 ∨ n = 5993)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (Odd n ∧ ¬ _root_.OMA.S_oeis_a060003.Rep n) →
      (n = 1 ∨ n = 3 ∨ n = 17 ∨ n = 137 ∨ n = 227 ∨ n = 977 ∨ n = 1187 ∨ n = 1493 ∨
      n = 5777 ∨ n = 5993)

theorem main : H1 → H2 → OMA.R_oeis_a060003_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a060003_R1_H1_R1_H2_R1
