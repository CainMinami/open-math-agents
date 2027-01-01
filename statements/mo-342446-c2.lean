-- corrects: mo-342446
import Mathlib

/-!
# 双量子比特的 Hilbert–Schmidt 绝对可分概率

原题 https://mathoverflow.net/questions/342446 要求重新验证 Paul B. Slater 给出的精确比值。
取前三个特征值为积分坐标，第四个由迹为一确定。分母为整个有序单纯形的已知积分，
分子只对满足 Verstraete–Audenaert–De Moor 严格不等式的部分积分。
-/

namespace OMA.S_mo_342446_c2

open MeasureTheory

noncomputable def fourth (p : Fin 3 → ℝ) : ℝ := 1 - p 0 - p 1 - p 2

def orderedSeparable : Set (Fin 3 → ℝ) :=
  {p | p 0 ≥ p 1 ∧ p 1 ≥ p 2 ∧ p 2 ≥ fourth p ∧ fourth p ≥ 0 ∧
       p 0 - p 2 - 2 * Real.sqrt (p 1 * fourth p) < 0}

/-- 四个特征值的 Vandermonde 行列式的平方。 -/
noncomputable def hsMeasure (x y z w : ℝ) : ℝ :=
  ((x - y) * (x - z) * (x - w) * (y - z) * (y - w) * (z - w)) ^ 2

theorem main :
    (∫ p in orderedSeparable, hsMeasure (p 0) (p 1) (p 2) (fourth p)) / (1 / 9081072000) =
      29902415923 / 497664 +
        (-3217542976 + 5120883075 * Real.pi - 16386825840 * Real.arctan (Real.sqrt 2)) /
          (32768 * Real.sqrt 2) := by sorry

end OMA.S_mo_342446_c2
