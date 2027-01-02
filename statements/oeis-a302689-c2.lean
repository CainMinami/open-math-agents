-- corrects: oeis-a302689
import Mathlib

/-!
https://oeis.org/A302689 与 https://oeis.org/A258547

下标从 1 开始。按 A258547 的数组定义计数，修正 A302689 公式中的下标偏移。
将 (k+1) × 2 数组按位置重排。第 i 对为第 i 行左格与第 i+1 行右格
（行号从 0 开始），依次给出每个子块的西北角与东南角。
剩下的右上角和左下角各自独立取值。这样每个格子恰出现一次。
每行子块只有一个，故水平方向没有相邻反对角线需要比较。
-/
namespace OMA.S_oeis_a302689_c2

def a (n : ℕ) : ℤ := 4 + 2 ^ n - 4 * n

abbrev Diag := Bool × Bool

def weight (p : Diag) : ℕ := p.1.toNat + p.2.toNat

/-- 从下界 b 开始，逐个检查对角线和是否非递减。 -/
def valid : (k : ℕ) → ℕ → (Fin k → Diag) → Bool
  | 0, _, _ => true
  | k + 1, b, x =>
    decide (b ≤ weight (x 0)) && valid k (weight (x 0)) (Fin.tail x)

/-- 数组按两个自由角和所有子块的对角线编码，每个合格数组贡献 1。 -/
def A258547 (k : ℕ) : ℤ :=
  ∑ _corners : Bool × Bool, ∑ x : Fin k → Diag, if valid k 0 x then 1 else 0

theorem main : ∀ n : ℕ, 4 < n → a n = A258547 (n - 4) := by
  sorry

end OMA.S_oeis_a302689_c2
