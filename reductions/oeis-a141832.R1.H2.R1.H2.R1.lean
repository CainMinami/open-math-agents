import OMAReductions.R_oeis_a141832_R1_H2_R1

/-!
Refine H2 at n = 900.
-/

namespace OMA.R_oeis_a141832_R1_H2_R1_H2_R1

open OMA.S_oeis_a141832

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 900 → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

def H2 : Prop :=
  ∀ n : ℕ, 900 < n → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

theorem main : H1 → H2 → OMA.R_oeis_a141832_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 900
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a141832_R1_H2_R1_H2_R1
