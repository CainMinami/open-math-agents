-- corrects: mo-151747
import Mathlib

/-!
# 自变量为 x(1−x) 的 Gauss 超几何恒等式

原题 https://mathoverflow.net/questions/151747 给出的 Kummer 公式涉及额外因子 4。
这里分类不带前因子的直接等式，按原点处完整的 Taylor 级数理解。
两个下参数都排除非正整数，上参数任意。结论给出充要条件，特别是
右边必须终止于二次以内。例如 (−4,5;1) 与 (−2,20;2) 对应
1 − 20t + 70t²，其中 t = x(1−x)。
-/
namespace OMA.S_mo_151747_c2

/-- 由相邻项递推给出的 (a)ₙ (b)ₙ / ((c)ₙ n!)。 -/
noncomputable def gaussCoeff (a b c : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => (a + n) * (b + n) * gaussCoeff a b c n / ((c + n) * (n + 1 : ℂ))

noncomputable def gauss (a b c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (gaussCoeff a b c)

open PowerSeries in
theorem main : ∀ a b c a' b' c' : ℂ,
    (∀ n : ℕ, c + n ≠ 0) → (∀ n : ℕ, c' + n ≠ 0) →
    (gauss a b c = (gauss a' b' c').subst (X * (1 - X) : PowerSeries ℂ) ↔
      (a * b = 0 ∧ a' * b' = 0) ∨
      (2 * c = a + b + 1 ∧ a * b * c' = a' * b' * c ∧
        (((a + 2) * (b + 2) = 0 ∧ (a' + 1) * (b' + 1) = 0) ∨
         ((a + 4) * (b + 4) = 0 ∧ (a' + 2) * (b' + 2) = 0 ∧
          (a + 2) * (b + 2) * (c' + 1) = (a' + 1) * (b' + 1) * (c + 1))))) := by sorry

end OMA.S_mo_151747_c2
