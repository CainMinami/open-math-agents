-- corrects: mo-83084
import Mathlib

/-!
对实矩阵加法群的 Haar 测度限制到各行位于半径为二的去心开球的区域，
归一化后经逐行单位化的 Gram 映射推前。要求所得概率在整个相关矩阵空间上满支撑。
https://mathoverflow.net/questions/83084
-/
namespace OMA.S_mo_83084_c2
open MeasureTheory
noncomputable section
abbrev Rows (n : ℕ) := Fin n → Fin n → ℝ
variable {n : ℕ}
def energy (x : Rows n) (i : Fin n) := ∑ j, x i j * x i j
def region (n : ℕ) : Set (Rows n) :=
  {x | ∀ i, 0 < energy x i ∧ energy x i < 4}
def corr (x : Rows n) : Rows n :=
  fun i j => (∑ k, x i k * x j k) / (Real.sqrt (energy x i) * Real.sqrt (energy x j))
abbrev Correlation (n : ℕ) := {a : Rows n // (Matrix.of a).PosSemidef ∧ ∀ i, a i i = 1}

theorem main : ∀ (n : ℕ) (μ : Measure (Rows n)) [μ.IsAddHaarMeasure],
    ∃ (f : Rows n → Correlation n) (ν : Measure (Correlation n)),
      Measurable f ∧ (∀ x ∈ region n, (f x).val = corr x) ∧
      ν = ((μ (region n))⁻¹ • μ.restrict (region n)).map f ∧
      IsProbabilityMeasure ν ∧ ∀ U : Set (Correlation n), IsOpen U → U.Nonempty → 0 < ν U := by sorry
end
end OMA.S_mo_83084_c2
