-- corrects: mo-204206
import Mathlib

/-!
MathOverflow 204206, https://mathoverflow.net/questions/204206

An example among metric fractals. The interval with distance |x-y|^(2/3)
is a connected self-similar arc (the two halves have ratio 2^(-2/3)).
Its positive finite measure gives dimension 3/2. The second assertion
transfers exact measures to snowflakes of arbitrary sets. The metric here
is intrinsic to the example and no Euclidean Koch curve formula is claimed.
-/
namespace OMA.S_mo_204206_c2

open MeasureTheory Metric Metric.Snowflaking

instance snowMeas (X : Type) [MetricSpace X] (a : ℝ) (ha : 0 < a) (hb : a ≤ 1) :
    MeasurableSpace (Snowflaking X a ha hb) := borel _

instance snowBorel (X : Type) [MetricSpace X] (a : ℝ) (ha : 0 < a) (hb : a ≤ 1) :
    BorelSpace (Snowflaking X a ha hb) := ⟨rfl⟩

theorem main :
    Measure.hausdorffMeasure (3/2)
      ((toSnowflaking : ℝ ≃ Snowflaking ℝ (2/3) (by norm_num) (by norm_num)) ''
        Set.Icc 0 1) = 1 ∧
    ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (a : ℝ) (ha : 0 < a) (hb : a ≤ 1) (d : ℝ), 0 ≤ d → ∀ s : Set X,
      Measure.hausdorffMeasure (d / a)
        ((toSnowflaking : X ≃ Snowflaking X a ha hb) '' s) =
      Measure.hausdorffMeasure d s := by sorry

end OMA.S_mo_204206_c2
