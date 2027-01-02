-- corrects: mo-353251
import Mathlib

namespace OMA.S_mo_353251_c2

/-!
MathOverflow 353251, https://mathoverflow.net/questions/353251

对任意实数 α > 1 和复数 z，给出 Le Roy 函数的绝对收敛积分表示。
下式是嵌套的初等函数积分。内层两个实积分是同一权重的零阶和一阶
对数矩。外层用正弦的符号作权，在每个单位区间上积分一个光滑插值
的导数，从而提取端点值。积分中不使用原级数或任何移位参数的级数。
把常数项单列后，公式在 z = 0 也成立。
-/

open MeasureTheory Set

noncomputable def moment (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x + 1)

noncomputable def logMoment (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (x + 1) * (Real.log t * Real.exp (-t))

noncomputable def kernel (α : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ↑(Real.sin (x * Real.pi) / |Real.sin (x * Real.pi)|) *
    (Complex.exp (↑x * Complex.log (-z) - ↑(α * Real.log (moment x))) *
      (Complex.log (-z) - ↑(α * (logMoment x / moment x))))

theorem main :
    (∀ x : ℝ, 0 < x →
      IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x + 1)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => t ^ (x + 1) * (Real.log t * Real.exp (-t))) (Ioi 0)) ∧
    ∀ α : ℝ, 1 < α → ∀ z : ℂ,
      IntegrableOn (kernel α z) (Ioi 0) ∧
      HasSum (fun k : ℕ => z ^ k / (↑((k.factorial : ℝ) ^ α) : ℂ))
        (1 + z * (1 - ∫ x in Ioi (0 : ℝ), kernel α z x) / 2) := by
  sorry

end OMA.S_mo_353251_c2
