-- corrects: oeis-a202057
import Mathlib

namespace OMA.S_oeis_a202057_c2

/-!
OEIS A202057 与 A201278。A201047、A201269、A201268 列出整数 x、y、d，
A201278 另列与点相伴的二次扩张。这里按 A202054–A202056 取 d > 0。

为明确扩张与整点的关系，采用 Danilov 恒等式的参数表示。将 Elkies 在
https://people.math.harvard.edu/~elkies/M263.12/ 9 月 24 日讲义中的变量
换成 2t - 1，等式两边除以 64。令 F = t² + 4t - 1，G = t² + t - 1，
便有 F³ - G² ((t + 5)² + 1) = 27 (2t - 1)。在 x = u F、y = u G w 中，
w² = u ((t + 5)² + 1)，故辅助根式 √((t + 5)² + 1) = |w| / √u
生成的域为 ℚ(√u)。等价地，消去 t 得到关于 u 的方程
d² + 270 d u³ + 3645 u⁶ = 2916 x u⁵。

取 u = 13 即得 A233379、A233392、A233391 的公式。取 u = k 并依次取
t = 2, 33, 2, 112, 13, 263, 19/2, 510，得到 A202054–A202056 的前八组
整点数据。下文还要求整点满足 A200656 的极值和原始性条件。

扩张按 ℚ 上的域理解，即 u 与 k 相差一个非零有理数的平方因子。例如
A201047 与 A201278 的第一项 x = 1942、k = 10 对应 u = 18/5、
t = 64/3、w = 50。A202057 对 k 本身作素因子限制，允许 k 带平方因子，例如 8。
-/

/-- A202057 对根号下整数的条件。 -/
def listed (k : ℕ) : Prop :=
  (¬ ∃ n : ℕ, n ^ 2 = k) ∧
  ∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 1 ∨ p % 4 = 2

/-- A200656 的极值与原始性条件。两侧严格不等式恰表示 y 是离 √(x³)
最近的整数，因为整数的平方根不可能是半整数。 -/
def primaryExtremal (x y d : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < d ∧ x ^ 3 = y ^ 2 + d ∧
  (2 * y - 1) ^ 2 < 4 * x ^ 3 ∧ 4 * x ^ 3 < (2 * y + 1) ^ 2 ∧
  ¬ ∃ m : ℕ, 1 < m ∧ m ^ 2 ∣ x ∧ m ^ 3 ∣ y ∧ m ^ 6 ∣ d

/-- 给定有理参数 u，要求三个整数来自同一组 Danilov 参数。 -/
def danilovPoint (x y d : ℕ) (u : ℚ) : Prop :=
  ∃ t w : ℚ, w ^ 2 = u * ((t + 5) ^ 2 + 1) ∧
    (x : ℚ) = u * (t ^ 2 + 4 * t - 1) ∧
    (y : ℚ) = u * (t ^ 2 + t - 1) * w ∧
    (d : ℚ) = 27 * u ^ 3 * (2 * t - 1)

/-- 原始极值整点所对应的二次扩张为 ℚ(√k)。 -/
def mordellExtension (k : ℕ) : Prop :=
  ∃ x y d : ℕ, primaryExtremal x y d ∧
    ∃ r : ℚ, r ≠ 0 ∧ danilovPoint x y d ((k : ℚ) * r ^ 2)

/-- A202057 猜想对所有正的非平方整数 k 给出的充要条件。 -/
theorem main : ∀ k : ℕ, 0 < k → (¬ ∃ n : ℕ, n ^ 2 = k) →
    (mordellExtension k ↔ listed k) := by sorry

end OMA.S_oeis_a202057_c2
