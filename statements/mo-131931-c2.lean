-- corrects: mo-131931
import Mathlib

/-!
原题 https://mathoverflow.net/questions/131931
沿用 Barry Cipra 的负连分数解释。边长为 3k、2k 英尺时，换算成英寸后
对角线的平方为 1872 k²。Pell 方程给出任意大的同形实例。
误差的倒数与 2n 的距离恰等于原误差，故两次接近整数是同一现象。
-/

namespace OMA.S_mo_131931_c2

noncomputable def gap (k n : ℕ) : ℝ :=
  n - Real.sqrt ((12 * (3 * (k : ℝ))) ^ 2 + (12 * (2 * (k : ℝ))) ^ 2)

theorem main :
    (∀ B : ℕ, ∃ k n : ℕ, B < k ∧ n ^ 2 = 1872 * k ^ 2 + 1) ∧
    (∀ k n : ℕ, 0 < k → n ^ 2 = 1872 * k ^ 2 + 1 →
      0 < gap k n ∧ gap k n < 1 / (2 * (n : ℝ) - 1) ∧
      1 / gap k n = 2 * (n : ℝ) - gap k n) ∧
    (649 : ℕ) ^ 2 = 1872 * 15 ^ 2 + 1 ∧
    0 < gap 15 649 ∧ gap 15 649 < 1 / 1000 ∧
    1 / gap 15 649 = 1298 - gap 15 649 ∧
    (∀ f : ℝ, 0 ≤ f → f < 1 → 1 / gap 15 649 ≠ 1298 + 1 / (24073 + f)) := by
  sorry

end OMA.S_mo_131931_c2
