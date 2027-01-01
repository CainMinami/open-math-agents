-- corrects: mo-279281
import Mathlib

namespace OMA.S_mo_279281_c2

noncomputable def Phi (z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Iic z, Real.exp (-(u ^ 2) / 2)

noncomputable def f (a b c d σ τ x : ℝ) : ℝ :=
  a * Phi (-x + σ * Real.sqrt τ) - (b + c * Real.exp (-d * τ)) * Phi (-x)

noncomputable def bound (a b c d τ : ℝ) : ℝ :=
  (|a| + |b + c * Real.exp (-d * τ)|) * (Real.sqrt (2 * Real.pi))⁻¹

/-!
对任意正整数 n，在 [-5,5] 的 10n + 1 个等距网格点上计算原函数。
保留残差绝对值不超过 Lipschitz 上界乘以网格间距的点。
这里使用实数运算和标准正态 CDF 求值。候选集双向逼近整个零点集，
包括多根情形。区间内无根时，候选集最终为空。
-/
noncomputable def candidates (a b c d σ τ : ℝ) (n : ℕ) : Finset ℝ :=
  ((Finset.range (10 * n + 1)).image (fun k : ℕ => (k : ℝ) / n - 5)).filter
    (fun y => |f a b c d σ τ y| ≤ bound a b c d τ * (1 / (n : ℝ)))

open Filter in
theorem main :
    ∀ a b c d σ τ : ℝ, 0 ≤ τ →
      (∀ x ∈ Set.Icc (-5 : ℝ) 5, f a b c d σ τ x = 0 →
        ∀ n : ℕ, 0 < n → ∃ y ∈ candidates a b c d σ τ n, |y - x| ≤ 1 / (n : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y ∈ candidates a b c d σ τ n,
        ∃ x ∈ Set.Icc (-5 : ℝ) 5, f a b c d σ τ x = 0 ∧ |y - x| < ε) := by
  sorry

end OMA.S_mo_279281_c2
