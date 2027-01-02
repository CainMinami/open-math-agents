-- corrects: mo-450548
import Mathlib

/-!
MathOverflow 450548, https://mathoverflow.net/questions/450548

给出对任意确定初值都适用的充分条件。允许漂移和噪声系数依赖状态。
用连续过程 (X,W) 的联合鞅问题表述 Itô 方程
  dX = X b(X) dt + X a(X) dW.
测试函数为 u(t) (p x + q w + d)²，其中 u 为任意 C¹ 函数。
这些仿射函数的平方张成所有二次及以下多项式。取常数时间权重时，
一次项给出漂移 (x b(x), 0)，二次项给出协方差率矩阵
  ((x a(x))², x a(x); x a(x), 1).
特别地，混合项指定了驱动 X 的正是 W。确定初值和线性增长保证有限
时域内所需的矩存在，因此使用真鞅形式。时间权重对应确定性分部积分。
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_450548_c2

/-- 从加权平方中减去联合生成元（含时间导数）的积分。 -/
noncomputable def compensated {Ω : Type} (X W : ℝ≥0 → Ω → ℝ) (b a : ℝ → ℝ)
    (p q d : ℝ) (u du : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  u t * (p * X t ω + q * W t ω + d)^2 -
    ∫ s in (0 : ℝ)..(t : ℝ),
      let x := X s.toNNReal ω
      let z := p * x + q * W s.toNNReal ω + d
      du s * z^2 + u s * (2 * z * p * x * b x + (p * x * a x + q)^2)

/-- 乘性 Itô 方程的联合鞅问题。 -/
def IsSolution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (X W : ℝ≥0 → Ω → ℝ) (x₀ : ℝ) (b a : ℝ → ℝ) : Prop :=
  IsBrownianReal W P ∧ Adapted F W ∧ Adapted F X ∧
  (∀ᵐ ω ∂P, X 0 ω = x₀ ∧ Continuous (fun t => X t ω)) ∧
  ∀ (p q d : ℝ) (u du : ℝ → ℝ), Continuous du → (∀ s, HasDerivAt u (du s) s) →
    Martingale (compensated X W b a p q d u du) F P

theorem main :
    ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) (X W : ℝ≥0 → Ω → ℝ) (x₀ : ℝ) (b a : ℝ → ℝ),
      (∃ L : ℝ≥0, LipschitzWith L b ∧ LipschitzWith L a) →
      (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ |a x| ≤ B) →
      IsSolution P F X W x₀ b a →
      (∃ c : ℝ, 0 < c ∧ ∀ x, 2 * b x + (a x)^2 ≤ -c) →
      ∀ r θ : ℝ≥0, 0 < r → 0 < θ →
        ∀ᵐ ω ∂P, ∃ T : ℝ≥0, 0 < T ∧ ∀ t ∈ Set.Icc T (T + θ), |X t ω| < (r : ℝ) := by
  sorry

end OMA.S_mo_450548_c2
