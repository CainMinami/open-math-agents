import OMAReductions.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a230030.R1.H1.R1.H2.R1.H2.R1 at k = 324; the finite range is checked by computation. -/

namespace OMA.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 299 < k → k ≤ 324 → ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d

def H2 : Prop := ∀ k : ℕ, 324 < k → ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d

theorem H1_holds : H1 := by
  intro k hlo hhi
  interval_cases k <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 324
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1_H2_R1
