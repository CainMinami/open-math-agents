-- corrects: mo-311533
import Mathlib

/-!
Sum of the binomial coefficients `C(n, p)` over primes `p ≤ n`, https://mathoverflow.net/questions/311533
Credit: @pankajarm
This is a partial answer: two unconditional elementary bounds for `S n = ∑_{p ≤ n prime} C(n, p)`.
Upper: `S n + n ≤ 2^(n-1) + C(n, 2)` for `n ≥ 1` (every prime other than `2` is odd, and `1` is odd but not prime).
Lower: `C(n, ⌊n/4⌋) ≤ S n` for `n ≥ 8` (Bertrand's postulate gives a prime in `(⌊n/4⌋, ⌊n/2⌋]`).
The asymptotic formula for `S n` and sharper bounds are not covered.
-/

namespace OMA.S_mo_311533_c2

/-- `S n = ∑_{p ≤ n, p prime} C(n, p)`. -/
def S (n : ℕ) : ℕ := ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, n.choose p

theorem main : (∀ n : ℕ, 1 ≤ n → S n + n ≤ 2 ^ (n - 1) + n.choose 2) ∧
    (∀ n : ℕ, 8 ≤ n → n.choose (n / 4) ≤ S n) := by
  sorry

end OMA.S_mo_311533_c2
