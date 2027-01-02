-- corrects: mo-88967
import Mathlib

/-!
# 代数指数幂的乘法增长与两类超越数

问题见 https://mathoverflow.net/questions/88967 。固定 z 的任意一个对数 L，
包括取 L = Complex.log z 的主值情形。对整函数 w ↦ exp (w L)，代数输入中
给出代数值的点构成文献中的 exceptional set，参见 Diego Marques 的
“On the arithmetic nature of hypertranscendental functions at complex points”。
这里用另一个可量化的性质回答原帖关于“更超越”的提问。

只观察本身都超越的两个幂 x 和 y，数出所有 0 ≤ i,j ≤ N 的 x^i y^j
在相差一个非零代数因子意义下有多少个不同的值。这衡量它们模代数数的乘法独立性。
对有理线性无关的代数指数，I 型总达到最大值 (N+1)^2。II 型则从任意一个
超越幂出发都能找到另一个超越幂，指数仍有理线性无关，计数却恰为 2N+1。
两个判据均为充要条件。这种比较不主张一般的多项式代数独立性。
-/

namespace OMA.S_mo_88967_c2

open Complex

def IsTypeI (z L : ℂ) : Prop :=
  Transcendental ℚ z ∧ ∀ b : ℂ, b ≠ 0 → IsAlgebraic ℚ b → Transcendental ℚ (exp (b * L))

def IsTypeII (z L : ℂ) : Prop :=
  Transcendental ℚ z ∧ ∃ b : ℂ, b ≠ 0 ∧ IsAlgebraic ℚ b ∧ IsAlgebraic ℚ (exp (b * L))

/-- 有理线性无关，清除分母后用整数系数表述。 -/
def Independent (u v : ℂ) : Prop :=
  ∀ m n : ℤ, (m : ℂ) * u + (n : ℂ) * v = 0 → m = 0 ∧ n = 0

/-- 只允许幂值自身超越的代数指数。 -/
def Sample (L u : ℂ) : Prop :=
  IsAlgebraic ℚ u ∧ Transcendental ℚ (exp (u * L))

/-- x 在复数域中张成的代数数直线。 -/
def algLine (x : ℂ) : Set ℂ := {y | ∃ a : ℂ, IsAlgebraic ℚ a ∧ y = a * x}

noncomputable def gridCount (x y : ℂ) (N : ℕ) : ℕ := by
  classical
  exact (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).image
    (fun p : ℕ × ℕ => algLine (x ^ p.1 * y ^ p.2))).card

theorem main :
    ∀ z L : ℂ, exp L = z → Transcendental ℚ z →
      (IsTypeI z L ↔
        ∀ u v : ℂ, Sample L u → Sample L v → Independent u v →
          ∀ N : ℕ, gridCount (exp (u * L)) (exp (v * L)) N = (N + 1) ^ 2) ∧
      (IsTypeII z L ↔
        ∀ u : ℂ, Sample L u → ∃ v : ℂ, Sample L v ∧ Independent u v ∧
          ∀ N : ℕ, gridCount (exp (u * L)) (exp (v * L)) N = 2 * N + 1) := by
  sorry

end OMA.S_mo_88967_c2
