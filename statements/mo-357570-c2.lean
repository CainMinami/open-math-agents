-- corrects: mo-357570
import Mathlib

/-!
# 多元正态分布的混合绝对分数阶矩

原题 https://mathoverflow.net/questions/357570 明确列出的绝对矩版本。
给出只用参数、初等函数和有限和的二重极限公式。固定尺度 m，先令
Bernstein 次数 n 趋于无穷，再令 m 趋于无穷。允许奇异协方差。
-/

namespace OMA.S_mo_357570_c2

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)

variable {k : ℕ}

/-- 对频率作有限平移，对应空间变量中乘以 (1 + sin ⟪x,w⟫)/2。 -/
def shift (w : Vec k) (F : Vec k → ℂ) (u : Vec k) : ℂ :=
  (F u + (F (u - w) - F (u + w)) * Complex.I / 2) / 2

/-- 一个坐标的 Bernstein 和。负方向的平移算子给出互补因子。 -/
def mix (n : ℕ) (m a : ℝ) (w : Vec k) (F : Vec k → ℂ) (u : Vec k) : ℂ :=
  ∑ j : Fin (n + 1),
    ((↑((n.choose j : ℝ) * |m * (2 * (j.val : ℝ) / n - 1)| ^ a)) : ℂ) *
      ((shift w)^[j.val] ((shift (-w))^[n - j.val] F)) u

/-- 在高斯特征函数上逐坐标应用有限和，最后取零频率的实部。 -/
def samples (μ : Vec k) (S : Matrix (Fin k) (Fin k) ℝ) (ν : Fin k → ℝ)
    (m n : ℕ) : ℝ :=
  ((List.finRange k).foldr
    (fun i => mix n m (ν i) (EuclideanSpace.single i (m : ℝ)⁻¹))
    (fun u : Vec k => Complex.exp (⟪u, μ⟫ * Complex.I - u ⬝ᵥ S *ᵥ u / 2))
    (0 : Vec k)).re

theorem main :
    ∀ (k : ℕ) (μ : Vec k) (S : Matrix (Fin k) (Fin k) ℝ) (ν : Fin k → ℝ),
      S.PosSemidef → (∀ i, 0 < ν i) →
      Integrable (fun x : Vec k => ∏ i, |x i| ^ ν i) (multivariateGaussian μ S) ∧
      ∃ L : ℕ → ℝ, (∀ m, Tendsto (samples μ S ν m) atTop (𝓝 (L m))) ∧
        Tendsto L atTop (𝓝 (∫ x, ∏ i, |x i| ^ ν i ∂multivariateGaussian μ S)) := by sorry

end

end OMA.S_mo_357570_c2
