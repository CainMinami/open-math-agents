-- corrects: oeis-a114698
import Mathlib

/-!
https://oeis.org/A114698
按 Jeffery 的猜想从零编号，第 k 项对应 k+1 阶矩阵。
最后一个等价式精确指出原递推在 n > 1 范围内的反例。
-/
namespace OMA.S_oeis_a114698_c2
open PowerSeries

def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ↑(min i.val j.val + 1)

noncomputable def a (k : ℕ) : ℚ :=
  Matrix.trace ((M (k + 1))⁻¹ ^ 3)

theorem main :
    a 0 = 1 ∧ a 1 = 18 ∧
    (∀ k : ℕ, 1 ≤ k → a k = 20 * (k : ℚ) - 2) ∧
    (PowerSeries.mk a * (1 - X) ^ 2 = 1 + 16 * X + 3 * X ^ 2) ∧
    (∀ n : ℕ, n > 1 → (a n = 2 * a (n - 1) - a (n - 2) ↔ n ≠ 2)) := by
  sorry

end OMA.S_oeis_a114698_c2
