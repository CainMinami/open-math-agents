-- corrects: mo-166228
import Mathlib

/-!
# 四点凸位概率与并行凸包筛选
原题 https://mathoverflow.net/questions/166228

全平面上没有平移不变的概率分布。给定任意相对于面积绝对连续的概率律，
四次独立采样的凸位概率由 Sylvester 公式确定。均匀采样于凸域时，积分就是
三个样本张成的三角形的期望面积与该域面积之比。

原题允许分组依赖坐标，未规定分组规则。对单位圆盘和单位正方形分别证明，
即使固定为五个独立均匀样本，任意正轮数后，以下两种分组的期望存活比例
仍然严格不同。使用开区域，边界的面积为零。比例的分母是起始点数。
-/

namespace OMA.S_mo_166228_c2

open MeasureTheory Set
open scoped ENNReal
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Quad := Point × Point × Point × Point

def inside (a b c d : Point) : Prop := a ∈ convexHull ℝ ({b,c,d} : Set Point)

def convexFour (q : Quad) : Prop :=
  let (a,b,c,d) := q
  ¬ inside a b c d ∧ ¬ inside b c d a ∧ ¬ inside c d a b ∧ ¬ inside d a b c

def square : Set Point := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
def disc : Set Point := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

abbrev Sample := Fin 5 → Point
abbrev Order5 := List (Fin 5)

/- 五点及其后继状态每轮至多有一组，余点保留。四个判断都基于同一组原始坐标。 -/
open Classical in
def step (x : Sample) : Order5 → Order5
  | a :: b :: c :: d :: rest =>
    (if inside (x a) (x b) (x c) (x d) then [] else [a]) ++
    (if inside (x b) (x c) (x d) (x a) then [] else [b]) ++
    (if inside (x c) (x d) (x a) (x b) then [] else [c]) ++
    (if inside (x d) (x a) (x b) (x c) then [] else [d]) ++ rest
  | l => l

/- 若常规组四点都保留且换入第五点恰好只会淘汰它，就交换末两点。 -/
open Classical in
def reorder (x : Sample) : Order5 :=
  if convexFour (x 0, x 1, x 2, x 3) ∧
      ¬ inside (x 0) (x 1) (x 2) (x 4) ∧ ¬ inside (x 1) (x 2) (x 4) (x 0) ∧
      ¬ inside (x 2) (x 4) (x 0) (x 1) ∧ inside (x 4) (x 0) (x 1) (x 2)
  then [0,1,2,4,3] else [0,1,2,3,4]

def survival (D : Set Point) (order : Sample → Order5) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Sample, (((step x)^[i] (order x)).length : ℝ≥0∞) / 5
    ∂Measure.pi (fun _ : Fin 5 => ProbabilityTheory.cond (volume : Measure Point) D)

theorem main :
    (¬ ∃ μ : Measure Point, IsProbabilityMeasure μ ∧ μ.IsAddLeftInvariant) ∧
    (∀ μ : Measure Point, IsProbabilityMeasure μ → μ ≪ volume →
      (μ.prod (μ.prod (μ.prod μ))) {q | convexFour q} +
        4 * (∫⁻ t : Point × Point × Point,
          μ (convexHull ℝ ({t.1,t.2.1,t.2.2} : Set Point)) ∂μ.prod (μ.prod μ)) = 1) ∧
    (∀ D ∈ ({disc, square} : Set (Set Point)), ∀ i : ℕ,
      survival D reorder (i+1) < survival D (fun _ => [0,1,2,3,4]) (i+1)) := by
  sorry

end
end OMA.S_mo_166228_c2
