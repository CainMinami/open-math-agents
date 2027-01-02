-- corrects: oeis-a360533
import Mathlib

/-!
A360533 asks whether every odd-indexed diagonal contains infinitely many primes.
https://oeis.org/A360533 specifies the array and identifies w(n,n+1) as diagonal 1.
https://oeis.org/A191360 gives the two signed indexing cases. In the negative
case we start at column 1, shifting the running index so both coordinates are positive.
-/

namespace OMA.S_oeis_a360533_c2

def entry (r c : ℕ) : ℕ := r + (r + c - 2) * (r + c - 1) / 2

/-- The nth entry of diagonal d, counting from n = 1. -/
def diagonal (d : ℤ) (n : ℕ) : ℕ :=
  if 0 ≤ d then entry n (n + d.toNat)
  else entry (n + (-d).toNat) n

theorem main : ∀ d : ℤ, Odd d →
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ diagonal d n = p}.Infinite := by
  sorry

end OMA.S_oeis_a360533_c2
