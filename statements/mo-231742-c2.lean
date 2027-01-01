-- corrects: mo-231742
import Mathlib

/-!
MathOverflow 231742（https://mathoverflow.net/questions/231742）。

向量值分布作用在光滑紧支撑的余向量场上。这里要求分布散度由两个在 U 内
局部有限的正测度之差表示。对闭区域 G 取外侧通量，因此计入边界上的散度质量。
用光滑截断的负微分代替外法向面积元。结论包括截断的存在、边界局部性及
通量极限与截断选择无关。对任意紧集都成立，因而也适用于光滑边界。
-/

namespace OMA.S_mo_231742_c2
open Filter Set MeasureTheory TopologicalSpace
open scoped Topology Distributions

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {U : Opens (Space n)}

noncomputable def differential (φ : 𝓓(U, ℝ)) : 𝓓(U, Space n →L[ℝ] ℝ) :=
  TestFunction.fderivCLM ℝ ⊤ ⊤ φ

def OuterCutoffs (G : Set (Space n)) (χ : ℕ → 𝓓(U, ℝ)) : Prop :=
  (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧
  (∀ k, ∀ᶠ x in 𝓝ˢ G, χ k x = 1) ∧
  (∀ V : Set (Space n), IsOpen V → G ⊆ V → ∀ᶠ k in atTop, tsupport (χ k) ⊆ V)

theorem main : ∀ (n : ℕ) (U : Opens (Space n)) (G : Set (Space n)),
    IsCompact G → G ⊆ U →
    ∀ (F : 𝓓(U, Space n →L[ℝ] ℝ) →L[ℝ] ℝ) (μ ν : Measure (Space n)),
    (∀ K : Set (Space n), IsCompact K → K ⊆ U → μ K < ⊤ ∧ ν K < ⊤) →
    (∀ φ : 𝓓(U, ℝ), -F (differential φ) = (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν)) →
    (∃ χ : ℕ → 𝓓(U, ℝ), OuterCutoffs G χ) ∧
    ∀ χ : ℕ → 𝓓(U, ℝ), OuterCutoffs G χ →
      (∀ V : Set (Space n), IsOpen V → frontier G ⊆ V →
        ∀ᶠ k in atTop, tsupport (differential (χ k)) ⊆ V \ G) ∧
      Tendsto (fun k => -F (differential (χ k))) atTop (𝓝 (μ.real G - ν.real G)) := by sorry

end OMA.S_mo_231742_c2
