-- corrects: oeis-a282350
import Mathlib

/-!
# OEIS A282350

来源 https://oeis.org/A282350 （Sudharsan Rajendiran）

只陈述 A282350 本身的系数正性。原条目提及的四面体数和八面体数猜想仅为背景。
生成函数为二十面体数生成级数的十五次幂，因此系数计数有序表示。
由于第 k 个二十面体数至少为 k，求 n 次项只需考虑下标 0 到 n。
下标 0 对应 0，可补足十五项，故正性等价于每个自然数都是至多十五个二十面体数之和。
-/

namespace OMA.S_oeis_a282350_c2

/-- 第 k 个二十面体数（A006564）。 -/
def ico (k : ℕ) : ℕ := k * (5 * k ^ 2 - 5 * k + 2) / 2

/-- A282350 的第 n 项，从 n = 0 开始。 -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin 15 → Fin (n + 1) => ∑ i, ico (f i) = n).card

theorem main : ∀ n : ℕ, 0 < a n := by sorry

end OMA.S_oeis_a282350_c2
