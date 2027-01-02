-- corrects: oeis-a052130
import Mathlib

/-!
OEIS A052130, https://oeis.org/A052130
采用 Corneth 评论中的取整阈值。稳定要求从当前层起所有后续计数都相等。
-/
namespace OMA.S_oeis_a052130_c2

def counted (m n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ m)).filter fun k => ArithmeticFunction.cardFactors k = m - n

def N (m n : ℕ) : ℕ := (counted m n).card

theorem main : ∀ n m : ℕ, 2 ≤ n → n ≤ m →
    ((∀ j : ℕ, m ≤ j → N j n = N m n) ↔
      ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ ≤ m) := by
  sorry

end OMA.S_oeis_a052130_c2
