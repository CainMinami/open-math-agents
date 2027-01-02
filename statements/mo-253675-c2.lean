-- corrects: mo-253675
import Mathlib

/-!
# Asymptotical control of the measure of tubes covering compact subsets of Hausdorff dimension zero

Source: https://mathoverflow.net/questions/253675
Credit: @yhay81

The question asks whether for a `C¹` submanifold `M` of dimension `n` and a bounded subset `S`
of Hausdorff dimension `k ≤ n`, the surface measure of the `ε`-tube around `S` satisfies
`μ(T(ε) ∩ M) = O(ε^{n - k})` as `ε → 0`.

The parent statement `mo-253675` specialized to `M = ℝ` (`n = 1`, `k = 0`) with only
`Bornology.IsBounded S`, allowing non-closed sets such as `ℚ ∩ [0, 1]` whose `ε`-tube covers
the entire interval `[0, 1]` for every `ε > 0`.

`main` states the corrected claim requiring `IsCompact S` (closed and bounded), which rules out
non-closed dense subsets while still testing the `n = 1, k = 0` case of the question.
Not covered: higher-dimensional submanifolds `M` or the additional hypothesis that `S` is a
smooth submanifold.
-/

namespace OMA.S_mo_253675_c2

open MeasureTheory

theorem main : ∀ S : Set ℝ, IsCompact S → dimH S = 0 →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      volume {x : ℝ | ∃ y ∈ S, dist x y < ε} ≤ ENNReal.ofReal (C * ε) := by
  sorry

end OMA.S_mo_253675_c2
