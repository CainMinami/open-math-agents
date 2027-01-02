import OMAReductions.R_oeis_a356295_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 157055068.
-/

namespace OMA.R_oeis_a356295_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 78527534 < n → n ≤ 157055068 → (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p

def H2 : Prop :=
  ∀ n : ℕ, 157055068 < n → (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p

theorem main : H1 → H2 → OMA.R_oeis_a356295_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 157055068
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a356295_R1_H2_R1_H2_R1_H2_R1_H2_R1
