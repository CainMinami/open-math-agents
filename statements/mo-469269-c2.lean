-- corrects: mo-469269
import Mathlib

/-!
MathOverflow 469269, https://mathoverflow.net/questions/469269

保留原帖所写的正向不等式，并处理原帖提出的全阶矩增长条件。
该条件强制整个支撑上的 Fourier L¹ 范数不超过 ε，进而可证明反向估计。
对每个 q > 1，反向因子为 D(μ,q) q^(2k)，其中 D 与 k 无关，可依赖 μ 和 q。
反向估计是补充结论，原帖没有明言要求反向。

采用非负扩展积分。即使 Fourier L¹ 范数为无穷，球上截断的测试函数
也足以恢复这个上确界。增长条件下，支撑上的所有配对均绝对可积，
且作为信号的函数对 μ 几乎处处可测。
-/
namespace OMA.S_mo_469269_c2
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Signal (d : ℕ) := Lp (α := Space d) ℂ 2
local instance signalBorel (d : ℕ) : MeasurableSpace (Signal d) := borel (Signal d)
abbrev Test (d : ℕ) := {ψ : Lp (α := Space d) ℂ ∞ // ‖ψ‖ = 1}

def fourier {d : ℕ} (φ : Signal d) : Signal d := Lp.fourierTransformₗᵢ (Space d) ℂ φ

def pairing {d : ℕ} (ψ : Test d) (φ : Signal d) : ℝ≥0∞ :=
  ‖∫ x : Space d, ψ.val x * fourier φ x‖ₑ

def mass {d : ℕ} (φ : Signal d) : ℝ≥0∞ := ∫⁻ x : Space d, ‖fourier φ x‖ₑ

def A {d : ℕ} (μ : Measure (Signal d)) (k : ℕ) : ℝ≥0∞ :=
  ⨆ ψ : Test d, ∫⁻ φ in {φ : Signal d | ‖φ‖ = 1}, pairing ψ φ ^ (2*k) ∂μ

def B {d : ℕ} (μ : Measure (Signal d)) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ φ in {φ : Signal d | ‖φ‖ = 1}, mass φ ^ (2*k) ∂μ

theorem main : ∀ d : ℕ, 1 ≤ d → ∀ (μ : Measure (Signal d)) [IsProbabilityMeasure μ],
    (∀ᵐ φ ∂μ, ‖φ‖ = 1) →
    LowerSemicontinuous (mass (d := d)) ∧
    (∀ φ : Signal d, (⨆ ψ : Test d, pairing ψ φ) = mass φ) ∧
    (∀ k : ℕ, 1 ≤ k → A μ k ≤ B μ k) ∧
    ∀ C ε : ℝ≥0, 0 < C → 0 < ε →
      (∀ k : ℕ, 1 ≤ k → A μ k ≤ (C : ℝ≥0∞) * ε ^ (2*k)) →
      (∀ φ ∈ μ.support, mass φ ≤ ε) ∧
      (∀ ψ : Test d, (∀ φ ∈ μ.support, Integrable (fun x => ψ.val x * fourier φ x)) ∧
        AEMeasurable (pairing ψ) μ) ∧
      (∀ k : ℕ, 1 ≤ k → B μ k ≤ (ε : ℝ≥0∞) ^ (2*k)) ∧
      ∀ q : ℝ≥0, 1 < q → ∃ D : ℝ≥0, 0 < D ∧
        ∀ k : ℕ, 1 ≤ k → B μ k ≤ (D : ℝ≥0∞) * (q : ℝ≥0∞) ^ (2*k) * A μ k := by sorry

end
end OMA.S_mo_469269_c2
