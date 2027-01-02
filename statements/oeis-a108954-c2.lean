-- corrects: oeis-a108954
import Mathlib

/-!
# A108954 的普通生成函数

来源 https://oeis.org/A108954，Benedict W. J. Irwin 于 2017 年提出的双重求和公式。

第一部分在自然数形式幂级数的逐系数拓扑中，先对 j 求和，再对 i 求和。
第二部分是解析加强，确定复数生成函数的收敛域，并在域内证明双重级数绝对收敛
且按原顺序求和得到同一生成函数。
-/

namespace OMA.S_oeis_a108954_c2

open scoped PowerSeries.WithPiTopology

/-- A108954 从 1 开始，公式在 0 处自动给出零常数项。 -/
def a (n : ℕ) : ℕ := Nat.primeCounting (2 * n) - Nat.primeCounting n

/-- Irwin 双重级数的单项，求和范围外取零。 -/
def term {R : Type} [MonoidWithZero R] (x : R) (i j : ℕ) : R :=
  if 0 < i ∧ i ≤ j ∧ Nat.Prime (i + j) then x ^ j else 0

theorem main :
    (∃ row : ℕ → PowerSeries ℕ,
      (∀ i, HasSum (term PowerSeries.X i) (row i)) ∧
      HasSum row (PowerSeries.mk a)) ∧
    ∀ z : ℂ,
      (Summable (fun n : ℕ => (a n : ℂ) * z ^ n) ↔ ‖z‖ < 1) ∧
      (‖z‖ < 1 →
        Summable (fun p : ℕ × ℕ => ‖term z p.1 p.2‖) ∧
        HasSum (fun i => ∑' j, term z i j) (∑' n, (a n : ℂ) * z ^ n)) := by
  sorry

end OMA.S_oeis_a108954_c2
