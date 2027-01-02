-- corrects: mo-312297
import Mathlib

/-!
# CAT(0) 多面体复形上的中值度量

原题 https://mathoverflow.net/questions/312297 询问同一点集上是否存在中值度量。
这里直接对所有 CAT(0) 空间陈述结论，因而包含带内在 CAT(0) 度量的多面体复形，
无需对胞腔、维数或局部有限性作进一步限制。

任取基点 o，新度量沿每条从 o 出发的测地线保留原距离，处处支配原距离，
且保留固定 o 的所有原等距自同构。新度量的线段可按弧长唯一分点。
原题没有要求保留拓扑。AGenevois 的回答另外讨论了双 Lipschitz 等价且对全部
复形自同构不变的加强版，这里的结论不作这两项要求。
-/

namespace OMA.S_mo_312297_c2

/-- CAT(0) 的平方距离比较条件。对边长 L 上距起点 r 的分点，
将通常的比较不等式乘以 L，以便同时处理退化的边。 -/
def IsCATZero (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ r : ℝ, 0 ≤ r → r ≤ dist x y →
    ∃ p : X, dist x p = r ∧ dist p y = dist x y - r ∧
      ∀ z : X, dist x y * dist p z ^ 2 ≤
        (dist x y - r) * dist x z ^ 2 + r * dist y z ^ 2 - dist x y * r * (dist x y - r)

/-- 三个闭度量区间恰有一个公共点。 -/
def IsMedian {X : Type} (d : X → X → ℝ) : Prop :=
  ∀ x y z : X, ∃! m : X, d x m + d m y = d x y ∧
    d x m + d m z = d x z ∧ d y m + d m z = d y z

/-- 每对端点之间，按弧长指定的每个位置都有唯一分点。 -/
def UniqueSegments {X : Type} (d : X → X → ℝ) : Prop :=
  ∀ x y : X, ∀ r : ℝ, 0 ≤ r → r ≤ d x y →
    ∃! p : X, d x p = r ∧ d p y = d x y - r

/-- 相对于原度量的三个性质。参数 d 表示新距离。 -/
def Radial {X : Type} [MetricSpace X] (o : X) (d : X → X → ℝ) : Prop :=
  (∀ x y : X, dist x y ≤ d x y) ∧
  (∀ x y : X, dist o x + dist x y = dist o y → d x y = dist x y) ∧
  (∀ f : X ≃ᵢ X, f o = o → ∀ x y : X, d (f x) (f y) = d x y)

theorem main : ∀ (X : Type) [g : MetricSpace X], IsCATZero X → ∀ o : X,
    ∃ M : MetricSpace X, IsMedian M.dist ∧ UniqueSegments M.dist ∧
      @Radial X g o M.dist := by sorry

end OMA.S_mo_312297_c2
