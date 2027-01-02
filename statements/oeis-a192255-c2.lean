-- corrects: oeis-a192255
import Mathlib

/-!
OEIS A192255（https://oeis.org/A192255），Greg Dresden 于 2023-10-10 给出的猜想。
按 A192254 的程序，第 n 项取 p(n-1) 经 X² → X+1 化简后的一次项系数。
原式的求和上限多了 1，首项即为反例。这里保留原式供反证。
父题把左边移到 a(n+1)，所得恒等式不能证明原猜想。
-/

namespace OMA.S_oeis_a192255_c2

open Polynomial

noncomputable def p : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => p n + X ^ (n + 1) * C (((n : ℤ) + 2) ^ 2)

noncomputable def a (n : ℕ) : ℤ := (p (n - 1) %ₘ (X ^ 2 - X - 1)).coeff 1

theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = ∑ i ∈ Finset.Icc 1 (n + 1), (i : ℤ) ^ 2 * (Nat.fib (i - 1) : ℤ) := by sorry

end OMA.S_oeis_a192255_c2
