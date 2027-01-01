-- corrects: mo-352708
import Mathlib

open CompactlySupported MeasureTheory TopologicalSpace

namespace OMA.S_mo_352708_c2

/-- 每个标准 Borel 空间都存在与原可测结构相容的第二可数局部紧 Hausdorff 拓扑，
使得原空间的每个有限测度都是唯一一个正线性泛函的 Riesz 表示测度。 -/
theorem main : ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X],
    ∃ _t : TopologicalSpace X, ∃ _h : T2Space X, ∃ _l : LocallyCompactSpace X,
    ∃ _b : BorelSpace X, SecondCountableTopology X ∧
      ∀ (μ : Measure X) [IsFiniteMeasure μ],
        ∃! Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ, RealRMK.rieszMeasure Λ = μ := by
  sorry

end OMA.S_mo_352708_c2
