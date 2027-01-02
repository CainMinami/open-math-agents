-- corrects: mo-315051
import Mathlib

/-!
# Jordan 可测集生成的 σ 代数与解析集、普遍可测集的关系

原题 https://mathoverflow.net/questions/315051
在实直线上，普遍可测指对每个有限 Borel 测度的完备化都可测。
两个见证同时给出原题所问的四个不包含关系。
-/

namespace OMA.S_mo_315051_c2

open MeasureTheory Set

def jordan : Set (Set ℝ) :=
  {s | Bornology.IsBounded s ∧ volume (frontier s) = 0}

def inSigmaJordan (s : Set ℝ) : Prop :=
  @MeasurableSet ℝ (MeasurableSpace.generateFrom jordan) s

def universallyMeasurable (s : Set ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → NullMeasurableSet s μ

theorem main :
    (∃ s : Set ℝ, AnalyticSet s ∧ universallyMeasurable s ∧ ¬ inSigmaJordan s) ∧
    (∃ t : Set ℝ, inSigmaJordan t ∧ ¬ AnalyticSet t ∧ ¬ universallyMeasurable t) := by
  sorry

end OMA.S_mo_315051_c2
