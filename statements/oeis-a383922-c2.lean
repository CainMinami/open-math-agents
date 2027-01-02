-- corrects: oeis-a383922
import Mathlib

/-!
# OEIS A383922 的递归函数在 3 处的精确值

来源 https://oeis.org/A383922 及 Jianing Song 的 Notes on A383922。
这里的 m₀ 是 Erickson 的原递归。x + m₀(x) 是可熔数，但不要求它是
严格大于 x 的最小可熔数。后一个问题涉及 Xu 另行讨论的函数 m。
-/

namespace OMA.S_oeis_a383922_c2

/-- 从 0 出发，有限次合法融合得到的实数。 -/
inductive Fusible : ℝ → Prop where
  | zero : Fusible 0
  | fuse {x y : ℝ} : Fusible x → Fusible y → |x - y| < 1 → Fusible ((x + y + 1) / 2)

/-- OEIS 给出的 m₀ 在整个实轴上满足的递归方程。 -/
def IsM0 (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, x < 0 → f x = -x) ∧
  (∀ x : ℝ, 0 ≤ x → f x = f (x - f (x - 1)) / 2)

theorem main : ∃ m₀ : ℝ → ℝ, IsM0 m₀ ∧
    (∀ g : ℝ → ℝ, IsM0 g → g = m₀) ∧
    (∀ x : ℝ, Fusible (x + m₀ x)) ∧
    m₀ 3 = (1 / 2 : ℝ) ^ (1541023937 : ℕ) ∧
    -Real.logb 2 (m₀ 3) = 1541023937 := by
  sorry

end OMA.S_oeis_a383922_c2
