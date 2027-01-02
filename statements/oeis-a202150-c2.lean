-- corrects: oeis-a202150
import Mathlib

/-!
# OEIS A202150 与 A202146 的奇数项

原题见 https://oeis.org/A202150 和 https://oeis.org/A202146 （Paul D. Hanna）。
整数形式幂级数的写法改编自 Sudharsan Rajendiran 的 A202146 陈述。

在第 n 个求和项中，乘积从 j = 1 到 n，n = 0 时空积给出常数 1。
由于每项含 X^n，取第 m 个系数时只需保留 n ≤ m 的项。
-/

namespace OMA.S_oeis_a202150_c2

open PowerSeries
open scoped Classical

/-- 对正整数 d，这是几何级数 1 / (1 - X^d)。 -/
def geom (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun i => if d ∣ i then 1 else 0

/-- A202146 的第 m 项，按原生成函数取系数。 -/
noncomputable def a202146 (m : ℕ) : ℤ :=
  coeff m (geom 1 * ∑ n ∈ Finset.range (m + 1),
    X ^ n * ∏ j ∈ Finset.Icc 1 n, ((1 - X ^ j) * geom (2 * j + 1)))

/-- A202150 从下标 0 开始采样。 -/
noncomputable def a202150 (n : ℕ) : ℤ :=
  a202146 (3 * n * (n + 1))

/-- 奇系数的位置恰为 3n(n+1)。第 n 个采样值为奇数，其前恰有 n 个奇数项。 -/
theorem main :
    (∀ m : ℕ, Odd (a202146 m) ↔ ∃ n : ℕ, m = 3 * n * (n + 1)) ∧
    (∀ n : ℕ, Odd (a202150 n) ∧
      ((Finset.range (3 * n * (n + 1))).filter fun m => Odd (a202146 m)).card = n) := by
  sorry

end OMA.S_oeis_a202150_c2
