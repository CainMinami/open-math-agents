-- corrects: mo-121964
import Mathlib

/-!
原题 https://mathoverflow.net/questions/121964 未指明正态变量或观测方式。
第一部分给出按权重抽取一个阶段的密度，第二部分给出独立可加量的密度。
两者均为附加建模条件下的答案。第三部分直接考察从 a 到 b 的首次到达。
以速度为正态量，第一阶段持续一个时间单位，第二阶段允许速度更新，
但每个时段的预定速度有同一新分布。路径只观测到首次碰到 b 为止。
速度的边缘分布指停止前预先抽取的计划，未按尚未到达这一事件做条件化。
即使固定切换时刻、两组参数且保证到达，首次到达的分布仍不唯一，
甚至可能有原子。这里 v 表示方差。
-/
namespace OMA.S_mo_121964_c2
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

structure Plan where
  initial : ℝ → ℝ
  next : ℝ → ℝ
  last : ℝ → ℝ

def Matches (p : Plan) (d : ℝ) (v : ℝ≥0) : Prop :=
  let P := gaussianReal 0 v
  Measurable p.initial ∧ Measurable p.next ∧ Measurable p.last ∧
  P.map p.initial = P ∧ P.map p.next = gaussianReal d v ∧ P.map p.last = gaussianReal d v

noncomputable def pos (p : Plan) (a x t : ℝ) : ℝ :=
  a + min t 1 * p.initial x + min (max (t - 1) 0) 1 * p.next x +
    max (t - 2) 0 * p.last x

def hitBy (p : Plan) (a b T : ℝ) : Set ℝ :=
  {x | ∃ t ∈ Icc 0 T, pos p a x t = b}

def firstAt (p : Plan) (a b T : ℝ) : Set ℝ :=
  {x | pos p a x T = b ∧ ∀ t ∈ Ico 0 T, pos p a x t ≠ b}

theorem main :
    (∀ (m n : ℝ) (v w : ℝ≥0), v ≠ 0 → w ≠ 0 →
      ∀ r s : ℝ≥0∞, r + s = 1 →
      IsProbabilityMeasure (r • gaussianReal m v + s • gaussianReal n w) ∧
      r • gaussianReal m v + s • gaussianReal n w =
        volume.withDensity (r • gaussianPDF m v + s • gaussianPDF n w)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
      (m n : ℝ) (v w : ℝ≥0), v ≠ 0 → w ≠ 0 → IndepFun X Y P →
      P.map X = gaussianReal m v → P.map Y = gaussianReal n w →
      P.map (X + Y) = volume.withDensity (gaussianPDF (m + n) (v + w))) ∧
    (∀ a b : ℝ, a < b → ∀ v : ℝ≥0, v ≠ 0 →
      ∃ p q : Plan, Matches p (b - a) v ∧ Matches q (b - a) v ∧
        hitBy p a b 4 = univ ∧ hitBy q a b 4 = univ ∧
        MeasurableSet (hitBy q a b 2) ∧
        gaussianReal 0 v (hitBy p a b 2) = 1 ∧
        gaussianReal 0 v (hitBy q a b 2) < 1 ∧
        MeasurableSet (firstAt p a b 2) ∧
        0 < gaussianReal 0 v (firstAt p a b 2)) := by sorry

end OMA.S_mo_121964_c2
