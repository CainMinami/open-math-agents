-- corrects: mo-235103
import Mathlib

/-!
MathOverflow 235103, Question on Wiener processes not hitting 0.
https://mathoverflow.net/questions/235103

The two independent standard normals may live on a separate probability space.
Time is nonnegative, including the case a = 0.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace OMA.S_mo_235103_c2

theorem main :
    ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
      (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (W : ℝ≥0 → Ω → ℝ) (X Y : Ω' → ℝ) (a b : ℝ≥0),
      IsBrownianReal W P → a < b →
      HasLaw X (gaussianReal 0 1) Q → HasLaw Y (gaussianReal 0 1) Q →
      IndepFun X Y Q →
      let p := P {ω | ∀ s ∈ Icc a b, W s ω ≠ 0}
      let q := P {ω | sSup ((fun v => W (a + v) ω - W a ω) '' Icc 0 (b - a)) < |W a ω|}
      let r := Q {ω | Real.sqrt ↑(b - a) * |Y ω| ≤ Real.sqrt ↑a * |X ω|}
      p = q ∧ q = r := by sorry

end OMA.S_mo_235103_c2
