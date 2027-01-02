import OMAReductions.R_oeis_a217729_R1
import Mathlib

/-! Threshold split of H2 of oeis-a217729.R1 at k = 281; the finite range is checked by computation. -/

namespace OMA.R_oeis_a217729_R1_H2_R1

open OMA.R_oeis_a217729_R1
open OMA.S_oeis_a217729
open OMA.S_oeis_a217729 (f)
open scoped BigOperators

def H1 : Prop := ∀ k : ℕ, 256 < k → k ≤ 281 → k % 2 = 1 → (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 31) ≤ 24^k → 24^k ≤ (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 33) → (f^[k]) 40 ≠ 40

def H2 : Prop := ∀ k : ℕ, 281 < k → k % 2 = 1 → (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 31) ≤ 24^k → 24^k ≤ (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 33) → (f^[k]) 40 ≠ 40

theorem H1_holds : H1 := by
  intro k hlo hhi
  interval_cases k <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a217729_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 281
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_oeis_a217729_R1_H2_R1
