-- corrects: mo-284126
import Mathlib

/-!
MathOverflow 284126 的问题是解释复几何的刚性。依照 Eremenko 的回答，
在任意维复坐标域上刻画全纯过渡映射所满足的一阶方程。
CR 算子把实微分 A 送到 v ↦ A(iv) - iA(v)。将 A 换成 ξ ⊗ a
得到主符号。非零实余向量处符号的核为零，即超定椭圆性。
这里直接沿复直线证明该方程的解析性和唯一延拓，后者对光滑映射失效。
-/

namespace OMA.S_mo_284126_c2
open Filter Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def CR (f : E → F) (x : E) : Prop :=
  DifferentiableAt ℝ f x ∧
  ∀ v : E, fderiv ℝ f x (Complex.I • v) = Complex.I • fderiv ℝ f x v

theorem main :
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F],
      (∀ (f : E → F) (x : E), DifferentiableAt ℂ f x ↔ CR f x) ∧
      (∀ (ξ : E →L[ℝ] ℝ), ξ ≠ 0 → ∀ a : F,
        (∀ v : E, ξ (Complex.I • v) • a = Complex.I • (ξ v • a)) → a = 0) ∧
      ∀ U : Set E, IsOpen U → ∀ f : E → F, (∀ x ∈ U, CR f x) →
        (∀ p v : E, AnalyticOnNhd ℂ (fun z : ℂ => f (p + z • v))
          {z : ℂ | p + z • v ∈ U}) ∧
        (IsPreconnected U → ∀ g : E → F, (∀ x ∈ U, CR g x) →
          ∀ p ∈ U, f =ᶠ[𝓝 p] g → Set.EqOn f g U)) ∧
    (∃ f g : ℂ → ℂ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 0] g ∧ f ≠ g) := by
  sorry

end OMA.S_mo_284126_c2
