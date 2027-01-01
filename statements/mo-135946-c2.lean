-- corrects: mo-135946
import Mathlib

/-!
# 凸体上允许不连续的不动点函数类
https://mathoverflow.net/questions/135946

给出一族充分条件。对每个 c ∈ [0,1)，要求 f(x) 是连续势函数的一个
下支撑抛物面的中心，允许额外的二次误差 c ‖y-x‖²。
等价地，将势函数加上 ‖x‖² 后，2 f(x) 给出带二次误差的下支撑斜率。
c = 0 时包括连续凸函数的次梯度选择（调整势函数的比例）。
在每个含两个不同点的凸体上，两点最近邻选择给出不连续的例子。
-/

namespace OMA.S_mo_135946_c2

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def potentialClass {d : ℕ} (K : Set (E d)) (c : ℝ) : Set (E d → E d) :=
  {f | ∃ u : E d → ℝ, ContinuousOn u K ∧
    ∀ x ∈ K, ∀ y ∈ K, u x + dist x (f x) ^ 2 ≤
      u y + dist y (f x) ^ 2 + c * dist x y ^ 2}

theorem main :
    ∀ (d : ℕ) (K : Set (E d)), K.Nonempty → IsCompact K → Convex ℝ K →
    ∀ c : ℝ, 0 ≤ c → c < 1 →
      (∀ f ∈ potentialClass K c, Set.MapsTo f K K → ∃ x ∈ K, f x = x) ∧
      (K.Nontrivial → ∃ f ∈ potentialClass K c, Set.MapsTo f K K ∧ ¬ ContinuousOn f K) := by
  sorry

end OMA.S_mo_135946_c2
