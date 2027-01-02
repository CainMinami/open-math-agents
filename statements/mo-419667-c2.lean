-- corrects: mo-419667
import Mathlib

/-!
# 长时间区间上的半线性抛物方程终值问题

原题 https://mathoverflow.net/questions/419667 允许有界空间区域，且作者确认可以避开 y = 0。
这里给出一般存在性的反例。只要区域包含下述闭正方形，时间足够长，
就不存在连续至终值、内部具有方程所需偏导数的经典解。无需指定侧边界条件。
常数只为给出显式的充分条件。结论不涉及短时间存在性或更弱的解。
-/

namespace OMA.S_mo_419667_c2

open Set

/-- 内部逐点满足原方程，并在整个空间区域上连续达到终值。 -/
def IsSolution (T : ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ × ℝ => u z.1 z.2.1 z.2.2) (Icc 0 T ×ˢ Ω) ∧
  (∀ x y : ℝ, (x, y) ∈ Ω → u T x y = -1) ∧
  ∀ t x y : ℝ, t ∈ Ioo 0 T → (x, y) ∈ Ω →
    DifferentiableAt ℝ (fun s => u s x y) t ∧
    DifferentiableAt ℝ (fun a => u t a y) x ∧
    DifferentiableAt ℝ (u t x) y ∧
    DifferentiableAt ℝ (deriv (fun a => u t a y)) x ∧
    DifferentiableAt ℝ (deriv (u t x)) y ∧
    deriv (fun s => u s x y) t + deriv (deriv (u t x)) y +
      deriv (deriv (fun a => u t a y)) x + (x - y) * deriv (u t x) y +
      (u t x y)^2 / (y * Real.sqrt y) + 1 = 0

theorem main : ∀ (T : ℝ) (Ω : Set (ℝ × ℝ)), 10^24 ≤ T → IsOpen Ω →
    (∀ z ∈ Ω, 0 < z.2) →
    (Icc (10^24) (3 * 10^24) ×ˢ Icc (10^24) (3 * 10^24)) ⊆ Ω →
    ¬ ∃ u : ℝ → ℝ → ℝ → ℝ, IsSolution T Ω u := by sorry

end OMA.S_mo_419667_c2
