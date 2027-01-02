-- corrects: mo-298209
import Mathlib

/-!
[原题](https://mathoverflow.net/questions/298209) 的约束不足以保证最小值存在。
即使允许在所有并列最优响应中自由选择，下面的例子也只有下确界。
控制在端点取单侧导数。零响应免去内层的扣款，外层预算仍计入 α 0。
-/

open MeasureTheory Set

namespace OMA.S_mo_298209_c2

def control (K : ℝ) (α : ℝ → ℝ) : Prop :=
  ∀ y ∈ Icc (0 : ℝ) 1, α y ∈ Icc 0 K ∧
    ∃ d : ℝ, HasDerivWithinAt α d (Icc 0 1) y ∧ |d| ≤ K

def responds (F : ℝ → ℝ → ℝ) (α : ℝ → ℝ) (t z : ℝ) : Prop :=
  z ∈ Icc (0 : ℝ) 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1,
    F t y - (if y = 0 then 0 else α y) ≤ F t z - (if z = 0 then 0 else α z)

def costs (F : ℝ → ℝ → ℝ) (K A : ℝ) : Set ℝ :=
  {v | ∃ α x : ℝ → ℝ, control K α ∧
    (∀ t ∈ Icc (0 : ℝ) 1, responds F α t (x t)) ∧
    IntervalIntegrable (fun t => α (x t)) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, α (x t)) ≤ A ∧
    IntervalIntegrable (fun t => F t (x t)) volume 0 1 ∧
    v = ∫ t in (0 : ℝ)..1, F t (x t)}

def payoff (t y : ℝ) : ℝ := t + max 1 (2 * t) * y

theorem main :
    ContinuousOn (Function.uncurry payoff) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun t => payoff t y) (Icc 0 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc 0 1) (payoff t)) ∧
    ∀ A : ℝ, 0 < A → A < 1 / 2 →
      costs payoff 1 A = Ioc (7 / 4 - A) (7 / 4) ∧
      IsGLB (costs payoff 1 A) (7 / 4 - A) ∧
      (7 / 4 - A) ∉ costs payoff 1 A := by
  sorry

end OMA.S_mo_298209_c2
