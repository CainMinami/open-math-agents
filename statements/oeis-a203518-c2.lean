-- corrects: oeis-a203518
import Mathlib

/-!
https://oeis.org/A203518 的首项下标为 1，A000178 的首项下标为 0。
这里按项次配对，第 n 项对应 0! 到 (n-1)! 的乘积。
-/
namespace OMA.S_oeis_a203518_c2

def a (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, (Nat.fib (i + 2) + Nat.fib (j + 2))

def sf (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, i.factorial

theorem main : ∀ n : ℕ, 1 ≤ n → sf n ∣ a n := by sorry

end OMA.S_oeis_a203518_c2
