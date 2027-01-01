-- corrects: mo-380707
import Mathlib

/-!
# 二次关系下的无理性度量
https://mathoverflow.net/questions/380707

回答主问题，给出两个实根都满足的上界。对无理数，采用一致下界的临界指数定义。
若归一化误差的下确界为零，则任意小的误差必涉及无界的分母。
反过来，若指数 t 有无穷多个有理逼近，则每个 s < t 的归一化误差
可小至任意程度，因为 |q|^(s-t) 趋于零。因此上确界与通常定义相同。
-/

namespace OMA.S_mo_380707_c2

open scoped ENNReal

def approximable (x s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p q : ℤ, q ≠ 0 ∧
    |x - (p : ℝ) / q| * |(q : ℝ)| ^ s < ε

noncomputable def irrationalityMeasure (x : ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : approximable x s), ENNReal.ofReal s

theorem main : ∀ α β : ℝ, 2 < α → Irrational α → α + β + 1 / β = 0 →
    Irrational β ∧ irrationalityMeasure β ≤ 2 * irrationalityMeasure α := by sorry

end OMA.S_mo_380707_c2
