-- corrects: oeis-a208460
import Mathlib

/-!
OEIS A208460, https://oeis.org/A208460 (Omar E. Pol).

Use unit grid coordinates (x,d) for a divisor d of x. Interpret prediction
as exact recovery from earlier columns along the 45-degree line x + d = n
through (n,0). Read its marked points in increasing height. The last
divisor n is known from the column number. Indices in the triangle start at 1.
-/

namespace OMA.S_oeis_a208460_c2

def diagonal (n : ℕ) : Finset ℕ :=
  (Finset.range n).biUnion fun x => x.divisors.filter fun d => x + d = n

def kthDivisor (n k : ℕ) : ℕ := n.divisors.sort.getD (k - 1) 0

def T (n k : ℕ) : ℕ := n - n.properDivisors.sort.getD (k - 1) 0

theorem main : ∀ n : ℕ, 2 ≤ n →
    (diagonal n).sort ++ [n] = n.divisors.sort ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n.properDivisors.card →
      kthDivisor n k ∈ (T n k).divisors ∧ T n k + kthDivisor n k = n := by
  sorry

end OMA.S_oeis_a208460_c2
