-- corrects: mo-515546
import Mathlib

/-!
Best known explicit constructions of large prime gaps, https://mathoverflow.net/questions/515546
Credit: @pankajarm
Background result, the non-constructive argument of the comment by Wojowu: if `D` is the number of primes `p`
with `n < p ≤ 2n`, then `(n+1)^D ≤ 4^n`, since their product divides `C(2n, n) ≤ 4^n`. Hence
`D ≤ n log 4 / log (n+1)`, so (consequence not formalized here) `(n, 2n]` has a prime-free run of length `≫ log n`.
The question (the best explicit construction, and whether Rankin's bound is explicit) is not covered.
The parent only restated the `n! + k` and `n# + k` constructions.
-/

namespace OMA.S_mo_515546_c2

theorem main : ∀ n : ℕ,
    (n + 1) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ 4 ^ n := by sorry

end OMA.S_mo_515546_c2
