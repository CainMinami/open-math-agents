import OMAReductions.R_oeis_a201993_R1_H2_R1

/-!
Refine H2 at n = 200.
-/

namespace OMA.R_oeis_a201993_R1_H2_R1_H2_R1

open OMA.S_oeis_a201993

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 200 → ∃ c : Fin ⌈rho*(n:ℝ)*(n-2) + n/2 + 1⌉₊ → EuclideanSpace ℝ (Fin 2), (∀ i, ‖c i‖ ≤ (n:ℝ)-1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ c : Fin ⌈rho*(n:ℝ)*(n-2) + n/2 + 1⌉₊ → EuclideanSpace ℝ (Fin 2), (∀ i, ‖c i‖ ≤ (n:ℝ)-1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))

theorem main : H1 → H2 → OMA.R_oeis_a201993_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a201993_R1_H2_R1_H2_R1
