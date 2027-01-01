-- corrects: mo-442056
import Mathlib

/-!
MathOverflow 442056，第 12 版（2026-10-12）。
https://mathoverflow.net/questions/442056

任意一组非零正交向量写成 eⱼ = rⱼ • bⱼ，其中 b 是标准正交基，rⱼ 为正长度。
球面均匀概率测度取归一化的 (N - 1) 维 Hausdorff 测度。
按原帖 (*) 及提问者关于 p = 1 的说明，常数可以依赖于给定数据。
保留奇点处的无穷值，并要求每个边际积分有限。
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace OMA.S_mo_442056_c2

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

noncomputable def surface (N : ℕ) : Measure (E N) :=
  (μH[((N - 1 : ℕ) : ℝ)]).restrict (Metric.sphere (0 : E N) 1)

noncomputable def sphereProbability (N : ℕ) : Measure (E N) :=
  (surface N Set.univ)⁻¹ • surface N

noncomputable def factor {N : ℕ} (e : E N) (x a : ℝ) (θ : E N) : ℝ≥0∞ :=
  (ENNReal.ofReal |⟪θ, e⟫ - x|) ^ (-a)

theorem main :
    ∀ N : ℕ, 3 ≤ N →
    ∀ (b : OrthonormalBasis (Fin N) ℝ (E N)) (r x α : Fin N → ℝ),
    (∀ j, 0 < r j) →
    Function.Injective x →
    (∀ j, 0 < α j ∧ α j < 1) →
    (∀ i j, i ≠ j → α i + α j < 1) →
    ∃ p : ℝ, 1 ≤ p ∧ p < 2 ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ j, (∫⁻ θ, factor (r j • b j) (x j) (p * α j) θ
          ∂sphereProbability N) < ⊤) ∧
        (∫⁻ θ, ∏ j, factor (r j • b j) (x j) (α j) θ ∂sphereProbability N) ≤
          ENNReal.ofReal C * ∏ j,
            (∫⁻ θ, factor (r j • b j) (x j) (p * α j) θ
              ∂sphereProbability N) ^ (1 / p) := by sorry

end OMA.S_mo_442056_c2
