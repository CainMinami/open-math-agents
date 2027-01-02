import OMAReductions.R_oeis_a054978_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 40.
-/

namespace OMA.R_oeis_a054978_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a054978

def H1 : Prop :=
  ∀ m : ℕ, 20 < m → m ≤ 40 → ∃ j ≤ 2 ^ m, lucky j % 4 ≠ lucky (j + 2 ^ m) % 4

def H2 : Prop :=
  ∀ m : ℕ, 40 < m → ∃ j ≤ 2 ^ m, lucky j % 4 ≠ lucky (j + 2 ^ m) % 4

theorem main : H1 → H2 → OMA.R_oeis_a054978_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 40
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a054978_R1_H1_R1_H2_R1_H2_R1
