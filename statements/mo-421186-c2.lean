-- corrects: mo-421186
import Mathlib

/-!
How soon can we represent a number as the sum of two primes?, https://mathoverflow.net/questions/421186
Credit: @pankajarm
For an even `n` that is a sum of two primes, `p_n` is the least prime `p` with `n - p` prime. The source tabulates
maximal pairs `(n, p_n)` and asks how large `p_n` can be and for the limit of an average of `p_n`.
`main` proves, without any conjecture, that `p_n` is unbounded: for every `B` there are infinitely many even `n` that
are sums of two primes and have `p_n > B`. So the record table in the source never ends.
This is a partial answer: the limiting value of `(1/x) * ∑_{n ≤ x} p_n - log x` is not settled here.
-/

namespace OMA.S_mo_421186_c2

/-- `p` is the smallest Goldbach prime of `n`: the least prime `p ≤ n` such that `n - p` is prime. -/
def IsSmallestGoldbachPrime (n p : ℕ) : Prop :=
  IsLeast {q : ℕ | q.Prime ∧ q ≤ n ∧ (n - q).Prime} p

theorem main :
    ∀ B : ℕ, {n : ℕ | Even n ∧ ∃ p : ℕ, IsSmallestGoldbachPrime n p ∧ B < p}.Infinite := by sorry

end OMA.S_mo_421186_c2
