import OMAReductions.R_oeis_a305884_R1_H2_R1

/-!
Refine H2 at n = 100.
-/

namespace OMA.R_oeis_a305884_R1_H2_R1_H2_R1

open OMA.S_oeis_a305884

def H1 : Prop :=
  ∀ n : ℕ, 50 < n → n ≤ 100 → ∃ T ∈ (terms n : Multiset ℕ).powerset, IsSquare (T.sum + 2*next (terms n))

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ T ∈ (terms n : Multiset ℕ).powerset, IsSquare (T.sum + 2*next (terms n))

theorem main : H1 → H2 → OMA.R_oeis_a305884_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 100
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a305884_R1_H2_R1_H2_R1
