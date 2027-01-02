import OMAReductions.R_oeis_a325638_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a325638.R1.H2.R1.H1.R1 at m = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a325638_R1_H2_R1_H1_R1_H2_R1

open OMA.R_oeis_a325638_R1_H2_R1_H1_R1
open OMA.S_oeis_a325638

def H1 : Prop := ∀ m : ℕ, 300 < m → m ≤ 325 → Odd m → ¬ IsSquare m → sigma m ≠ 2 * m

def H2 : Prop := ∀ m : ℕ, 325 < m → Odd m → ¬ IsSquare m → sigma m ≠ 2 * m

theorem H1_holds : H1 := by
  intro m hlo hhi
  interval_cases m <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a325638_R1_H2_R1_H1_R1.H2 := by
  intro hA hB m hlo
  by_cases hle : m ≤ 325
  · exact hA m (by omega) hle
  · exact hB m (by omega)

end OMA.R_oeis_a325638_R1_H2_R1_H1_R1_H2_R1
