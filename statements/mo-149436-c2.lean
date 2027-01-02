-- corrects: mo-149436
import Mathlib

/-!
MathOverflow 149436, https://mathoverflow.net/questions/149436

取连续至初始时刻的经典解，只在正时间要求微分方程成立。
无穷远的零边界条件逐时给出。最大值的两个导数在初始时刻均取右导数。
-/

namespace OMA.S_mo_149436_c2

open Set Filter Topology

theorem main :
    ∀ u : ℝ × ℝ → ℝ,
    ContinuousOn u (univ ×ˢ Ici 0) →
    (∀ t ≥ 0, Tendsto (fun x => u (x, t)) (cocompact ℝ) (𝓝 0)) →
    (∀ x, u (x, 0) = 3 * Real.exp (-(x ^ 2))) →
    (∀ t > 0, ∀ x, DifferentiableAt ℝ u (x, t) ∧
      DifferentiableAt ℝ (deriv (fun y => u (y, t))) x ∧
      deriv (deriv (fun y => u (y, t))) x + deriv (fun y => u (y, t)) x -
        deriv (fun s => u (x, s)) t = u (x, t) * (u (x, t) - 2) * (u (x, t) - 1)) →
    let g := fun t => ⨆ x : ℝ, u (x, t)
    (∀ t ≥ 0, IsGreatest (range (fun x => u (x, t))) (u (-t, t)) ∧ g t = u (-t, t)) ∧
    ∃ g₁ g₂ : ℝ → ℝ, ContinuousOn g₁ (Ici 0) ∧ ContinuousOn g₂ (Ici 0) ∧
      ∀ t ≥ 0, HasDerivWithinAt g (g₁ t) (Ici 0) t ∧
        HasDerivWithinAt g₁ (g₂ t) (Ici 0) t := by sorry

end OMA.S_mo_149436_c2
