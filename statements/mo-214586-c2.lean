-- corrects: mo-214586
import Mathlib

/-!
MathOverflow 214586，Tito Piezas III 的两个问题。
https://mathoverflow.net/questions/214586

采用一般的非奇异 Weierstrass 三次模型 y² = F(x)，允许非首一的 F。
有理变换在分母非零的每个有理解上都必须保解。两问均要求分式已约分，
并取次数至少为二以排除常值和恒等映射。第一问没有无穷性假设。
-/

namespace OMA.S_mo_214586_c2

open Polynomial

noncomputable def cubic (a b c d : ℚ) : ℚ[X] :=
  C a * X ^ 3 + C b * X ^ 2 + C c * X + C d

def coordinates (F : ℚ[X]) : Set ℚ := {x | ∃ y : ℚ, y ^ 2 = F.eval x}

def transformation (F g h : ℚ[X]) : Prop :=
  h ≠ 0 ∧ IsCoprime g h ∧ 2 ≤ max g.natDegree h.natDegree ∧
  ∀ x ∈ coordinates F, h.eval x ≠ 0 → g.eval x / h.eval x ∈ coordinates F

/-- 第一问的反例在全部有理仿射点上有定义，实际移动了有理横坐标，
且分子分母的 Galois 群都不可解。第二问对有无穷多个有理横坐标的每条
椭圆曲线断言存在分子分母的 Galois 群都可解的保解变换，且它移动无穷多个横坐标。 -/
theorem main :
    (∃ (a b c d : ℚ) (g h : ℚ[X]),
      let F := cubic a b c d
      a ≠ 0 ∧ F.Separable ∧ transformation F g h ∧
      (∀ x ∈ coordinates F, h.eval x ≠ 0) ∧
      (∃ x ∈ coordinates F, g.eval x / h.eval x ≠ x) ∧
      ¬ Group.IsSolvable g.Gal ∧ ¬ Group.IsSolvable h.Gal) ∧
    (∀ a b c d : ℚ, a ≠ 0 → (cubic a b c d).Separable →
      (coordinates (cubic a b c d)).Infinite →
      ∃ g h : ℚ[X], transformation (cubic a b c d) g h ∧
        Group.IsSolvable g.Gal ∧ Group.IsSolvable h.Gal ∧
        {x ∈ coordinates (cubic a b c d) |
          h.eval x ≠ 0 ∧ g.eval x / h.eval x ≠ x}.Infinite) := by
  sorry

end OMA.S_mo_214586_c2
