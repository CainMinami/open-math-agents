-- corrects: mo-332190
import Mathlib

/-!
# MathOverflow 332190 — Optimal Roth-type result in diophantine approximation

https://mathoverflow.net/questions/332190

原帖末段取 Lang 型估计中的 ε = 1，问能否让正下界常数的倒数至多按代数数
的高度多项式增长。这里按原帖未限制次数的表述，要求同一组 A > 0 和 k 对
所有实代数无理数适用，即 c(α) ≥ A / H(α)^k。若另允许 A 或 k 依赖次数，
则是不同的问题，本命题不处理该版本。

用以 α 为根的本原不可约整系数多项式 f 表示 α 的最小多项式（相差一个符号）。
原帖未指定高度的归一化方式，分别考虑朴素高度和绝对乘法 Weil 高度。
在 q = 1 处把 log q 改取 log 2，保留所有正分母。对每个 q ≥ 2 都原样使用
(q log q)²。
-/

namespace OMA.S_mo_332190_c2

open Polynomial

/-- 本原最小多项式的系数绝对值的最大值。 -/
noncomputable def naiveHeight (f : ℤ[X]) : ℝ := f.supNorm

/-- 绝对乘法 Weil 高度等于 Mahler 测度的次数方根。 -/
noncomputable def weilHeight (f : ℤ[X]) : ℝ :=
  (f.mapMahlerMeasure (algebraMap ℤ ℂ)) ^ (1 / (f.natDegree : ℝ))

/-- 对每个实代数无理数和每个既约分数成立的统一多项式高度界。 -/
def uniformBound (H : ℤ[X] → ℝ) : Prop :=
  ∃ (A : ℝ) (k : ℕ) (c : ℝ → ℝ), 0 < A ∧
    ∀ (α : ℝ) (f : ℤ[X]), f.IsPrimitive → Irreducible f → aeval α f = 0 →
      Irrational α →
      0 < c α ∧ A ≤ c α * H f ^ k ∧
      ∀ p q : ℤ, 0 < q → Int.gcd p q = 1 →
        c α / ((q : ℝ) * Real.log (max 2 (q : ℝ))) ^ 2 < |α - (p : ℝ) / (q : ℝ)|

/-- 两种常用高度中，是否至少有一种满足原帖所问的界？ -/
theorem main : uniformBound naiveHeight ∨ uniformBound weilHeight := by
  sorry

end OMA.S_mo_332190_c2
