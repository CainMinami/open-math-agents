-- corrects: oeis-a165978
import Mathlib

/-!
OEIS A165978（https://oeis.org/A165978），Lowell 的不重复猜想。
下标从 1 开始，0 仅作占位。每次在十进制末尾追加 1，再取最大素因子。
官方数据表 https://oeis.org/A165978/b165978.txt 在第 18 和 25 项均列出 43，
第 36 和 57 项也均为 15971。这里保留原猜想供反证。
-/

namespace OMA.S_oeis_a165978_c2

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => (10 * a (n + 1) + 1).primeFactors.sup id

theorem main : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n → a m ≠ a n := by sorry

end OMA.S_oeis_a165978_c2
