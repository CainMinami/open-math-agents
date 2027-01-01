import OMAReductions.R_oeis_a385676_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (800, 1600] at n = 1200.
-/

namespace OMA.R_oeis_a385676_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a385676 Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1200 → ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (sigmaPoly n p)

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → n ≤ 1600 → ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (sigmaPoly n p)

theorem main : H1 → H2 → OMA.R_oeis_a385676_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a385676_R1_H2_R1_H2_R1_H2_R1_H1_R1
