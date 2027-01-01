-- corrects: mo-312907
import Mathlib
namespace OMA.S_mo_312907_c2
open MeasureTheory Set
open scoped ENNReal

/-!
MathOverflow 312907 的两问均按减去散度惩罚的形式修正。
以 μ = P₀ 为参考，d 是概率密度。对可测可积的 Z，考虑收益和散度均有限的密度。
第一问取 φ(t) = (t - 1)²，此时散度就是 d 的方差。
第二问用 D 表示 φ 的有限定义域，在 D 外视为 +∞，实值代表在 D 外的取值无关紧要。

两问的一维公式均为 sup Eμ[d Z - φ(d)] = min_c {c + Eμ[φ*(Z - c)]}。
两边减去 Eμ[Z] 后，对偶被积函数 φ*(Z - c) - (Z - c) 由 t = 1 可知非负。
对任意实数 B，原问题以 B 为上界当且仅当存在 c 使对偶值不超过 B。
因此有限时最小值可取到，无界时每个 c 的对偶值均为 +∞。
-/

def duality {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ)
    (D : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ B : ℝ,
    (∀ d : Ω → ℝ, Measurable d → (∀ x, d x ∈ D) → Integrable d μ →
      Integrable (fun x => (d x - 1) * Z x) μ → Integrable (fun x => φ (d x)) μ →
      (∫ x, d x ∂μ) = 1 →
      (∫ x, ((d x - 1) * Z x - φ (d x)) ∂μ) ≤ B) ↔
    0 ≤ B ∧ ∃ c : ℝ, (∫⁻ x, ⨆ t : D,
      ENNReal.ofReal ((t.val - 1) * (Z x - c) - φ t.val) ∂μ) ≤ ENNReal.ofReal B

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ), Measurable Z → Integrable Z μ →
    duality μ Z (Ici 0) (fun t => (t - 1)^2) ∧
    ∀ (D : Set ℝ) (φ : ℝ → ℝ), D ⊆ Ici 0 → 1 ∈ interior D →
      Measurable φ → ConvexOn ℝ D φ → (∀ t ∈ D, 0 ≤ φ t) →
      φ 1 = 0 → HasDerivAt φ 0 1 → duality μ Z D φ := by sorry
end OMA.S_mo_312907_c2
