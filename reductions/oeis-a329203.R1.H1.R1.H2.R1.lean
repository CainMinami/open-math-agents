import OMAReductions.R_oeis_a329203_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a329203_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → (1 ≤ n ∧ ∀ m : ℕ, 1 < m → m * m < n → ¬ (n % (m ^ 2)).Prime) →
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 13 ∨ n = 17 ∨ n = 24 ∨
      n = 33 ∨ n = 40 ∨ n = 64 ∨ n = 76 ∨ n = 108 ∨ n = 116 ∨ n = 208 ∨ n = 220 ∨ n = 324 ∨
      n = 496 ∨ n = 504 ∨ n = 564 ∨ n = 1176)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (1 ≤ n ∧ ∀ m : ℕ, 1 < m → m * m < n → ¬ (n % (m ^ 2)).Prime) →
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 13 ∨ n = 17 ∨ n = 24 ∨
      n = 33 ∨ n = 40 ∨ n = 64 ∨ n = 76 ∨ n = 108 ∨ n = 116 ∨ n = 208 ∨ n = 220 ∨ n = 324 ∨
      n = 496 ∨ n = 504 ∨ n = 564 ∨ n = 1176)

theorem main : H1 → H2 → OMA.R_oeis_a329203_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a329203_R1_H1_R1_H2_R1
