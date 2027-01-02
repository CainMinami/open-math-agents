-- corrects: oeis-a295687
import Mathlib

/-!
# OEIS A295687
Peter Bala's series conjecture (Nov 27, 2021), https://oeis.org/A295687.
The index k + 1 runs over all positive integers. HasSum includes convergence.
-/
namespace OMA.S_oeis_a295687_c2

def a : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | n + 4 => a (n + 3) + a (n + 1) + a n

theorem main : ∀ n : ℕ, 1 ≤ n →
    HasSum (fun k : ℕ => (Nat.fib n : ℝ)^3 *
      (((k + 1 : ℕ) : ℝ)^2 * Nat.fib (n * (k + 1)) /
        (Nat.fib (n + 2) : ℝ)^(k + 1 + 1))) (a (2 * n + 7) : ℝ) := by
  sorry

end OMA.S_oeis_a295687_c2
