-- corrects: oeis-a119651
import Mathlib

/-!
OEIS A119651 (https://oeis.org/A119651), Colin Barker, 2019-10-24.
保留生成函数和闭式，否定原递推并刻画其精确成立范围。
-/
namespace OMA.S_oeis_a119651_c2

/-- 恰好 n 枚硬币的总面值减去 n 美分。每加一枚 1、5、10、25 美分硬币，
差额分别增加 0、4、9、24。减去固定的 n 不改变不同面值的个数。 -/
def excess : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 =>
    let s := excess n
    s ∪ s.image (· + 4) ∪ s.image (· + 9) ∪ s.image (· + 24)

def a (n : ℕ) : ℕ := (excess n).card

theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.X * (4 + 2 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 6 + PowerSeries.X ^ 7) ∧
    (¬ ∀ n : ℕ, n > 2 → (a n : ℤ) = 2 * (a (n - 1) : ℤ) - (a (n - 2) : ℤ)) ∧
    (∀ n : ℕ, n > 2 → ((a n : ℤ) = 2 * (a (n - 1) : ℤ) - (a (n - 2) : ℤ) ↔ n > 8)) ∧
    (∀ n : ℕ, n > 6 → a n = 24 * (n - 3)) := by sorry

end OMA.S_oeis_a119651_c2
