-- corrects: oeis-a006356
import Mathlib

/-!
# 多片玻璃反射路径数的渐近系数
来源 https://oeis.org/A006356 （Benoît Cloitre 的猜想）。

采用 Cloitre 的转移矩阵（四片情形见 https://oeis.org/A006357）。
每次转向交替从两端给玻璃片编号，从零起算。相邻编号之和小于 k，
所以在编号 i 之后，下一次转向有 0 到 k-i-1 可选。glassPaths k n i
计算从这一状态出发再转向 n 次的路径数。初始时全部 k 片都可选，
故取 i = 0。三片时依次得到 1, 3, 6, 14, 31, …。

排除单片情形。除给出整数系数多项式外，要求首项系数在有理数域上
的最小多项式也具有指定次数。
-/

namespace OMA.S_oeis_a006356_c2

open scoped Asymptotics

def glassPaths (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i => ∑ j ∈ Finset.range (k - i), glassPaths k n j

def glassSequence (k n : ℕ) : ℕ := glassPaths k n 0

noncomputable def growthRate (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) / Real.cos ((k : ℝ) * Real.pi / (2 * (k : ℝ) + 1))

theorem main : ∀ k : ℕ, 2 ≤ k → ∃ z : ℝ,
    (fun n : ℕ => (glassSequence k n : ℝ)) ~[Filter.atTop] (fun n => z * growthRate k ^ n) ∧
    1 < z ∧ z < 2 ∧ IsAlgebraic ℚ z ∧
    (minpoly ℚ z).natDegree = Nat.totient (2 * k + 1) / 2 ∧
    ∃ p : Polynomial ℤ, p.natDegree = Nat.totient (2 * k + 1) / 2 ∧
      p.eval₂ (Int.castRingHom ℝ) z = 0 := by
  sorry

end OMA.S_oeis_a006356_c2
