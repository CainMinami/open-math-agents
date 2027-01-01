-- corrects: mo-218345
import Mathlib

/-!
# 微分包含的连续选择
https://mathoverflow.net/questions/218345

给出实直线上的一个充分条件。每个状态的允许速度恰由有限条连续、
严格有序的分支给出，因而每个状态都有至少两个选择。对任意时间区间上
逐点满足包含关系的可微轨迹，存在一个全局连续选择使该轨迹满足相应的
常微分方程。这里不要求轨迹的导数连续。
-/

namespace OMA.S_mo_218345_c2

theorem main :
    ∀ (h : ℝ → Set ℝ) (n : ℕ), 2 ≤ n →
    ∀ f : Fin n → ℝ → ℝ, (∀ i, Continuous (f i)) →
      (∀ y, StrictMono (fun i => f i y)) →
      (∀ y, h y = Set.range (fun i => f i y)) →
    ∀ I : Set ℝ, I.OrdConnected → I.Nonempty →
    ∀ x : ℝ → ℝ, (∀ t ∈ I, HasDerivAt x (deriv x t) t ∧ deriv x t ∈ h (x t)) →
      ∃ F : ℝ → ℝ, Continuous F ∧ (∀ y, F y ∈ h y) ∧
        ∀ t ∈ I, deriv x t = F (x t) := by
  sorry

end OMA.S_mo_218345_c2
