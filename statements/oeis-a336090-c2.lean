-- corrects: oeis-a336090
import Mathlib

/-!
OEIS A336090（Benoit Cloitre，https://oeis.org/A336090）的正性猜想。

原条目把下界写成 n ≥ 15，但从 1 起编号的数表和条目中的 PARI 程序均给出
a(15) = 0。本修订保留原有计数定义，明确断言 15 是最后一个零点。
这里使用有限正则连分数的标准展开，计入整数部分，不把末项拆成以 1 结尾的两项。
-/

namespace OMA.S_oeis_a336090_c2

/-- 辗转相除的商的个数，最多进行 fuel 次除法。 -/
def cfLenAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, x, y => if y = 0 then 0 else 1 + cfLenAux fuel y (x % y)

/-- x/y 的连分数长度。每次非终止除法都会严格减小分母，故 y 步足够。 -/
def cfLen (x y : ℕ) : ℕ := cfLenAux y x y

/-- 计数范围含两端，按原条目允许 n 和 k 有公因子。 -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k).card

/-- A336090 的最后一个零点恰为 15。 -/
theorem main : a 15 = 0 ∧ ∀ n : ℕ, 15 < n → 1 ≤ a n := by sorry

end OMA.S_oeis_a336090_c2
