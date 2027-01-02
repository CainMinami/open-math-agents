import OMAReductions.R_oeis_a321855_R1_H2_R1
import Mathlib

/-!
Threshold split of `oeis-a321855.R1.H2.R1.H1` at `i = 1000`. `H1` (`6 ≤ i ≤ 1000`) is checked by
computation in its proof file (a partner `j ≤ 60` always works there); `H2` is the open tail.
-/

namespace OMA.R_oeis_a321855_R1_H2_R1_H1_R1

def H1 : Prop := ∀ i : ℕ, 6 ≤ i → i ≤ 1000 → ∃ j ≤ i, j ≠ 3 ∧ j ≠ 5 ∧
  (Nat.nth Nat.Prime i * Nat.nth Nat.Prime j - 2).Prime

def H2 : Prop := ∀ i : ℕ, 1000 < i → ∃ j ≤ i, j ≠ 3 ∧ j ≠ 5 ∧
  (Nat.nth Nat.Prime i * Nat.nth Nat.Prime j - 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a321855_R1_H2_R1.H1 := by
  intro h1 h2 i hi
  by_cases hle : i ≤ 1000
  · exact h1 i hi hle
  · exact h2 i (by omega)

end OMA.R_oeis_a321855_R1_H2_R1_H1_R1
