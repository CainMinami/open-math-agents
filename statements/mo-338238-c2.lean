-- corrects: mo-338238
import Mathlib

namespace OMA.S_mo_338238_c2

noncomputable def q (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

def disk (r : ℝ) := {v : ℝ × ℝ | 0 < q v ∧ q v < r ^ 2}

noncomputable def scale (r : ℝ) (v : ℝ × ℝ) :=
  Real.sqrt (r ^ 2 - q v) / Real.sqrt (q v)

noncomputable def f (r : ℝ) (v : ℝ × ℝ) := scale r v • (-v.2, v.1)

theorem main : ∀ r : ℝ, 0 < r →
    Set.BijOn (f r) (disk r) (disk r) ∧
    (∀ v ∈ disk r, (fderiv ℝ (f r) v).det = -1) ∧
    ∀ s : Set (ℝ × ℝ), MeasurableSet s → s ⊆ disk r →
      MeasureTheory.volume (f r '' s) = MeasureTheory.volume s := by sorry

end OMA.S_mo_338238_c2
