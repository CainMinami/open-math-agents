-- corrects: mo-273830
import Mathlib

/-!
MathOverflow 273830 的一个充分条件。用协方差 S 表示原题的 A⁻¹，
用 N(c,S) 积分即将原积分除以 √((2π)ⁿ/det A)。取 c = 0 得原式，
取 S = (1/2) Id 得平移核。允许任意有限正测度的 Fourier 变换，
要求频谱有各阶矩及下述指数矩。例如任意紧支撑频谱均满足，
包括单个非零频率及球上的均匀分布。指数矩控制复方向的增长，
由 Young 不等式，虚部为 y 时模至多为该指数矩乘 exp(yᵀS⁻¹y/2)。
下式将常系数算子 (1/2) ∑ᵢⱼ Sᵢⱼ ∂ᵢ∂ⱼ 的 k 次幂展开为对 k 对坐标的求和。
证明所用的 Fourier 公式见 Mathlib 的 MeasureTheory.iteratedFDeriv_charFun
和 ProbabilityTheory.charFun_multivariateGaussian。
-/

namespace OMA.S_mo_273830_c2
open MeasureTheory ProbabilityTheory Matrix
noncomputable section

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def heatTerm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (f : V n → ℂ)
    (c : V n) (k : ℕ) : ℂ :=
  (∑ p : Fin k → Fin n × Fin n,
    (∏ r, (S (p r).1 (p r).2 : ℂ)) *
    iteratedFDeriv ℝ (k + k) f c
      (Fin.append (fun r => EuclideanSpace.single (p r).1 1)
        (fun r => EuclideanSpace.single (p r).2 1))) / (2 ^ k * (k.factorial : ℂ))

theorem main : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ), S.PosDef →
    ∀ (c : V n) (μ : Measure (V n)) [IsFiniteMeasure μ],
    (∀ k : ℕ, MemLp id k μ) →
    Integrable (fun t : V n => Real.exp (|t ⬝ᵥ S *ᵥ t| / 2)) μ →
    HasSum (heatTerm S (charFun μ) c)
      (∫ x, charFun μ x ∂multivariateGaussian c S) := by
  sorry

end
end OMA.S_mo_273830_c2
