-- corrects: mo-134290
import Mathlib

/-!
MathOverflow 134290（https://mathoverflow.net/questions/134290）第一问。
研究原帖指定的实函数在整条实轴上的分段多项式结构和光滑性。
每点左右各有一个多项式表示。右侧多项式的次数至少按指数增长，
而且在任意右半轴上都有非光滑点。另两问要求方程在全域成立，未在此讨论。
-/

namespace OMA.S_mo_134290_c2

open Filter Polynomial
open scoped Topology ContDiff

noncomputable def a : ℝ := (9 - Real.sqrt 89) / 4

noncomputable def seed (x : ℝ) : ℝ :=
  a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a

def IsExtension (f : ℝ → ℝ) : Prop :=
  (∀ x, x ≤ 3 → f x = seed x) ∧
  (∀ x, 3 < x → f x = f (x - f (x - 1)) + f (x - f (x - 2)))

theorem main : ∃ f : ℝ → ℝ, IsExtension f ∧ (∀ g, IsExtension g → g = f) ∧
    (∀ x, 1 / 2 ≤ f x) ∧ Differentiable ℝ f ∧
    (∀ x : ℝ, ∃ p q : ℝ[X],
      (f =ᶠ[𝓝[≤] x] (fun t => p.eval t)) ∧
      (f =ᶠ[𝓝[≥] x] (fun t => q.eval t)) ∧
      p.leadingCoeff < 0 ∧ q.leadingCoeff < 0 ∧
      (∀ n : ℕ, (n : ℝ) + 2 ≤ x → 3 ^ (n + 1) ≤ q.natDegree)) ∧
    (∀ b : ℝ, ∃ x : ℝ, b < x ∧ ¬ ContDiffAt ℝ ∞ f x) := by sorry

end OMA.S_mo_134290_c2
