-- corrects: mo-158039
import Mathlib

/-!
# Mertens 函数的增长与 ζ 的重零点

原题 https://mathoverflow.net/questions/158039 征询能从哪些增长条件判断零点重数。
这里回答其中关于较弱的 Mertens 界及其最优性的问题，给出一种带频率的判据。

设 M(x) = O(√x log x)。令 x = exp u，则下方归一化积分是对
M(exp u) / (exp(u/2) u) 乘以 exp(-i Im(s) u) 后，按概率密度
d² u exp(-d u) 取的 Abel 平均。我们证明每个固定频率的极限都存在，
且恰在重零点对应的频率上非零。因此某个固定频率的 Mellin 积分达到
O(d⁻²) 而不能改进到 o(d⁻²)，当且仅当存在重零点。

逐点界若改进到 M(x) = o(√x log x)，则所有非平凡零点都是单零点。
这里不主张单凭逐点 Ω 估计就能推出重零点，也不涉及原帖另问的零点间距。
-/

namespace OMA.S_mo_158039_c2

open Filter Topology
open scoped ArithmeticFunction.Moebius

/-- Mertens 函数，视作取复数值以便作 Mellin 变换。 -/
noncomputable def M (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℂ)

noncomputable def scale (x : ℝ) : ℝ := x ^ (1 / 2 : ℝ) * Real.log x

/-- 当 Re s = 1/2 且 d > 0 时的归一化 Mellin 积分。 -/
noncomputable def abelMean (s : ℂ) (d : ℝ) : ℂ :=
  (d : ℂ) ^ 2 * ∫ x in Set.Ioi (1 : ℝ), M x * (x : ℂ) ^ (-(s + d) - 1)

theorem main :
    M =O[atTop] scale →
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ s : ℂ, s.re = 1 / 2 →
      (∀ d : ℝ, 0 < d → MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ M x * (x : ℂ) ^ (-(s + d) - 1)) (Set.Ioi 1)) ∧
      ∃ c : ℂ, Tendsto (abelMean s) (𝓝[>] 0) (𝓝 c) ∧
        (c ≠ 0 ↔ riemannZeta s = 0 ∧ deriv riemannZeta s = 0)) ∧
    ((∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ deriv riemannZeta ρ = 0) ↔
      ∃ s : ℂ, s.re = 1 / 2 ∧ ¬ Tendsto (abelMean s) (𝓝[>] 0) (𝓝 0)) ∧
    (M =o[atTop] scale →
      ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0) := by
  sorry

end OMA.S_mo_158039_c2
