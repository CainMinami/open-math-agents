-- corrects: mo-370851
import Mathlib

/-!
# 退化二次曲线与仿射共形几何的对偶
https://mathoverflow.net/questions/370851

实射影平面去掉顶点 [0:0:1] 后，[x:y:z] 对应欧氏平面中的无向直线
x u + y v + z = 0。这是 co-Euclidean plane 的直线模型，参见
https://encyclopediaofmath.org/wiki/Co-Euclidean_space 。
这里取完整的保锥群，故对偶侧包含伸缩和反射，得到的是相似几何。
下述关联式用逆像表示作用，因而复合顺序反转。第一部分给出每个
射影变换的唯一对偶相似变换，第二部分给出任意相似变换的射影实现。
-/

namespace OMA.S_mo_370851_c2

def Stabilizes (a b c d e f g h k : ℝ) : Prop :=
  a*(e*k-f*h)-b*(d*k-f*g)+c*(d*h-e*g) ≠ 0 ∧
  ∀ x y z : ℂ, x^2+y^2=0 ↔ (a*x+b*y+c*z)^2+(d*x+e*y+f*z)^2=0

def Similarity (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Function.Bijective F ∧ ∃ r : ℝ, 0 < r ∧ ∀ p q : ℝ × ℝ,
    ((F p).1-(F q).1)^2 + ((F p).2-(F q).2)^2 =
      r * ((p.1-q.1)^2 + (p.2-q.2)^2)

def DualAction (a b c d e f g h k : ℝ) (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ (x y z : ℝ) (p : ℝ × ℝ),
    (a*x+b*y+c*z)*p.1 + (d*x+e*y+f*z)*p.2 + (g*x+h*y+k*z) = 0 ↔
      x*(F p).1 + y*(F p).2 + z = 0

theorem main :
    (∀ a b c d e f g h k : ℝ, Stabilizes a b c d e f g h k →
      ∃! F, Similarity F ∧ DualAction a b c d e f g h k F) ∧
    (∀ F, Similarity F → ∃ a b c d e f g h k : ℝ,
      Stabilizes a b c d e f g h k ∧ DualAction a b c d e f g h k F) := by
  sorry

end OMA.S_mo_370851_c2
