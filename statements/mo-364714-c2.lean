-- corrects: mo-364714
import Mathlib

/-!
# 八个二次曲面的交集

原题 https://mathoverflow.net/questions/364714
对任意三个给定的单位方向，是否存在同一组数据，使方程组有两组本质不同的解？
按社区评审意见，固定 k 和 v 时将 u 与 -u 视为同一方向。
原题允许 k 为零。内积形式的单位长度条件和三个非零分母条件均保留。
-/

namespace OMA.S_mo_364714_c2

open scoped Matrix

abbrev Vec := Fin 3 → ℝ

def IsSolution (e q : Fin 3 → Vec) (x : ℝ × Vec × Vec) : Prop :=
  let (k, u, v) := x
  dotProduct u v = 0 ∧ dotProduct u u = 1 ∧
    ∀ i, dotProduct (e i) u ≠ 0 ∧
      k • (e i ⨯₃ u) + dotProduct (e i) u • (v - dotProduct (e i) v • e i)
        - dotProduct (e i) u • q i = 0

theorem main : ∀ e : Fin 3 → Vec, (∀ i, dotProduct (e i) (e i) = 1) →
    ∃ (q : Fin 3 → Vec) (x y : ℝ × Vec × Vec),
      x ≠ y ∧ x ≠ (y.1, -y.2.1, y.2.2) ∧ IsSolution e q x ∧ IsSolution e q y := by
  sorry

end OMA.S_mo_364714_c2
