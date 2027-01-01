-- corrects: mo-212540
import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace OMA.S_mo_212540_c2

/-- The strict crossing occurs arbitrarily near zero almost surely.
In particular the infimum is finite and the stopped absolute p-th power is integrable. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ p : ℝ, 1 < p →
    let S := fun (t : ℝ≥0) (ω : Ω) => sSup ((fun s => B s ω) '' Icc 0 t)
    let hits := fun ω => {t : ℝ≥0 | 0 < t ∧ S t ω > p / (p - 1) * |B t ω|}
    let τ := fun ω => sInf (hits ω)
    (∀ᵐ ω ∂P, (hits ω).Nonempty ∧ τ ω = 0) ∧
      Integrable (fun ω => |B (τ ω) ω| ^ p) P := by sorry

end OMA.S_mo_212540_c2
