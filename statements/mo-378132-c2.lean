-- corrects: mo-378132
import Mathlib

/-!
MathOverflow 378132. 对边长 π 的 Dirichlet 正方形，分离变量得到
正整数对 (i,j) 对应的特征值 i²+j²，按重数计。
第三项取 Gauss 圆误差的四分之一，余项为显式有界的轴修正。
在 25^n 及其前一个整数处，两项 Weyl 公式的误差至少有一个
达到对数级。更一般地，任何连续第三项都无法使余项有界。
-/
namespace OMA.S_mo_378132_c2

def disk (x : ℝ) : Set (ℤ × ℤ) :=
  {p | (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x}

def modes (x : ℝ) : Set (ℤ × ℤ) :=
  {p | p ∈ disk x ∧ 0 < p.1 ∧ 0 < p.2}

noncomputable def count (x : ℝ) : ℝ := (modes x).ncard

noncomputable def third (x : ℝ) : ℝ :=
  ((disk x).ncard - Real.pi * x) / 4

noncomputable def discrepancy (x : ℝ) : ℝ :=
  count x - (Real.pi / 4 * x - Real.sqrt x)

theorem main :
    (∀ x : ℝ, 0 ≤ x → discrepancy x =
      third x + (Real.sqrt x - ⌊Real.sqrt x⌋ - 1 / 4)) ∧
    (∀ n : ℕ, (n : ℝ) - 1 ≤
      |discrepancy (25^n)| + |discrepancy (25^n - 1)|) ∧
    (∀ F : ℝ → ℝ, Continuous F → ∀ B X : ℝ,
      ∃ x ≥ X, B < |discrepancy x - F x|) := by sorry

end OMA.S_mo_378132_c2
