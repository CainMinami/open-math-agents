-- corrects: mo-408526
import Mathlib

/-!
# MathOverflow 408526 · 已知三组二元边缘分布时 E[XYZ] 的锐界

原题 https://mathoverflow.net/questions/408526

允许任意实值坐标。用有界连续函数的逐点不等式检验一维候选分布 ν。
检验只需给定的三个二元边缘和 ν，完全不需要未知的三元联合分布。
通过检验恰好等价于 ν 可以实现为 XYZ 的分布。这也覆盖不相容的输入，
此时没有任何 ν 能通过检验。

对通常的有限期望，只纳入乘积可积的联合分布。相应的锐界是通过检验且有
有限一阶绝对矩的 ν 的均值下确界和上确界。用 EReal 容纳无界情形，
不预设极值可以取到。若没有可积的实现，两个集合都为空。
-/

namespace OMA.S_mo_408526_c2

open MeasureTheory
open scoped BoundedContinuousFunction

abbrev Joint := ProbabilityMeasure (ℝ × ℝ × ℝ)
abbrev PairLaw := ProbabilityMeasure (ℝ × ℝ)

noncomputable def xyz (w : ℝ × ℝ × ℝ) : ℝ := w.1 * w.2.1 * w.2.2

/-- 同一个三元概率律必须同时实现三个给定的边缘分布。 -/
def HasPairs (P Q R : PairLaw) (μ : Joint) : Prop :=
  (μ : Measure (ℝ × ℝ × ℝ)).map (fun w => (w.1, w.2.1)) = (P : Measure (ℝ × ℝ)) ∧
  (μ : Measure (ℝ × ℝ × ℝ)).map (fun w => (w.1, w.2.2)) = (Q : Measure (ℝ × ℝ)) ∧
  (μ : Measure (ℝ × ℝ × ℝ)).map Prod.snd = (R : Measure (ℝ × ℝ))

/-- 每个逐点上界都给出一个只涉及四个已指定分布的线性不等式。 -/
def PassesTests (P Q R : PairLaw) (ν : ProbabilityMeasure ℝ) : Prop :=
  ∀ (f g h : (ℝ × ℝ) →ᵇ ℝ) (k : ℝ →ᵇ ℝ) (c : ℝ),
    (∀ x y z : ℝ, f (x, y) + g (x, z) + h (y, z) + k (x * y * z) ≤ c) →
    (∫ p, f p ∂(P : Measure (ℝ × ℝ))) + (∫ p, g p ∂(Q : Measure (ℝ × ℝ))) +
    (∫ p, h p ∂(R : Measure (ℝ × ℝ))) + (∫ t, k t ∂(ν : Measure ℝ)) ≤ c

/-- 由边缘数据得到的变分公式，只对实线上的概率分布做优化。 -/
def testMeans (P Q R : PairLaw) : Set EReal :=
  {v | ∃ ν : ProbabilityMeasure ℝ, PassesTests P Q R ν ∧
    Integrable id (ν : Measure ℝ) ∧ v = ((∫ t, t ∂(ν : Measure ℝ)) : ℝ)}

/-- 与三组边缘相容并且乘积可积的联合分布所实现的期望。 -/
def jointMeans (P Q R : PairLaw) : Set EReal :=
  {v | ∃ μ : Joint, HasPairs P Q R μ ∧ Integrable xyz (μ : Measure (ℝ × ℝ × ℝ)) ∧
    v = ((∫ w, xyz w ∂(μ : Measure (ℝ × ℝ × ℝ))) : ℝ)}

theorem main :
    ∀ P Q R : PairLaw,
      (∀ ν : ProbabilityMeasure ℝ, PassesTests P Q R ν ↔
        ∃ μ : Joint, HasPairs P Q R μ ∧ (μ : Measure (ℝ × ℝ × ℝ)).map xyz = (ν : Measure ℝ)) ∧
      IsGLB (jointMeans P Q R) (sInf (testMeans P Q R)) ∧
      IsLUB (jointMeans P Q R) (sSup (testMeans P Q R)) := by sorry

end OMA.S_mo_408526_c2
