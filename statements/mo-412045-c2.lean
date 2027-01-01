-- corrects: mo-412045
import Mathlib

/-!
# 实直线上光滑双射的交换子

对任意半径，用两个端点的正向函数值精确判定位移上界。
正次数的迭代回返和迭代收敛到起点均等价于两函数在起点交换。
来源 https://mathoverflow.net/questions/412045
-/

namespace OMA.S_mo_412045_c2

noncomputable def comm (f g : ℝ ≃ ℝ) (x : ℝ) : ℝ :=
  f.symm (g.symm (f (g x)))

theorem main : ∀ f g : ℝ ≃ ℝ, ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → ∀ x : ℝ,
    (∀ r : ℝ, 0 ≤ r → (|x - comm f g x| ≤ r ↔
      f (g x) ∈ Set.uIcc (g (f (x - r))) (g (f (x + r))))) ∧
    ((∃ n : ℕ, 0 < n ∧ (comm f g)^[n] x = x) ↔ f (g x) = g (f x)) ∧
    (Filter.Tendsto (fun n : ℕ => (comm f g)^[n] x) Filter.atTop (nhds x) ↔
      f (g x) = g (f x)) := by sorry

end OMA.S_mo_412045_c2
