-- corrects: oeis-a135406
import Mathlib

/-!
# A135406 : Sum of squares of gaps between consecutive semiprimes

Source: https://oeis.org/A135406
Credit: @pankajarm

## The entry
Name: `Sum of squares of gaps between consecutive semiprimes.` Offset 1, data 4, 13, 14, 30, 31, 67, 68, 77, ...
Formula: `a(n) = SUM[k=1..n] A065516(k)^2 = SUM[k=1..n] (A001358(n+1) - A001358(n))^2` (the summation index k is meant).
Comment (Jonathan Vos Post, Dec 09 2007): `What is the semiprime analog of D. R. Heath-Brown's conjecture: Sum_{prime(n)<=N}
(prime(n)-prime(n-1))^2 ~ 2*N*log(N) and Marek Wolf's conjecture: Sum_{prime(n)<N} (prime(n)-prime(n-1))^2 = 2*N^2/pi(N) +
error term(N), pi(N)=A000720(n).`

## What is stated
This is a PARTIAL result towards the question, namely unconditional lower bounds for the growth of `a n`. Here `S 0 = 4, S 1 = 6, ...`
are the semiprimes in increasing order, and `a n` is the sum of the squares of the first `n` gaps, so the last semiprime involved is
`N = S n`, and exactly `n+1` semiprimes are at most `N`. The theorem says:
* `a 1 = 4, a 2 = 13, a 3 = 14, a 4 = 30`, as in the entry;
* `(S n - 4)^2 <= n * a n` for every `n`;
* for every `eps > 0` and all large `n`, `a n >= (1 - eps) * N^2 / (n+1)` with `N = S n`. The literal analogue of Wolf's main term is
  `2*N^2/(n+1)`, so `a n` is asymptotically at least one half of it;
* for every constant `C` and all large `n`, `a n >= C * S n`. So the sum grows faster than any multiple of `N`, as
  a main term of the Heath-Brown or Wolf type requires.
Not covered: any upper bound for `a n`, the constant 2, and an asymptotic formula. The question of the entry, what the true
analogue is, stays open.

## How it is settled
The second clause is the Cauchy-Schwarz inequality for the n gaps, whose sum is `S n - 4`. The last one also needs that
the semiprimes have density zero: a semiprime has a prime factor below a fixed bound K, or it is coprime to all primes below K. The
first kind is rare because primes have density zero, and the density of the second kind is the product of
`1 - 1/p` over `p < K`, which tends to 0 because the sum of `1/p` diverges.

## Earlier work
The parent statement compared two conjectural main terms with each other under a counting hypothesis; the comparison holds for any
function in place of the sum of squared gaps. This was reported by CydeWeys in review issue 188632 and confirmed by jswiergo,
sturdy4days and poyih. The bounds here are elementary and not claimed to be new.
-/

namespace OMA.S_oeis_a135406_c2

/-- A semiprime is a product of two primes, equal or not. -/
def IsSemiprime (m : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q

/-- The semiprimes in increasing order, counted from 0 (`S k` is A001358(k+1)). -/
noncomputable def S (k : ℕ) : ℕ := Nat.nth IsSemiprime k

/-- A135406: the sum of the squares of the first `n` gaps between consecutive semiprimes. -/
noncomputable def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (S (k + 1) - S k) ^ 2

theorem main :
    (a 1 = 4 ∧ a 2 = 13 ∧ a 3 = 14 ∧ a 4 = 30) ∧
    (∀ n : ℕ, (S n - 4) ^ 2 ≤ n * a n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (S n : ℝ) ^ 2 / ((n : ℝ) + 1) ≤ (a n : ℝ)) ∧
    (∀ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, C * (S n : ℝ) ≤ (a n : ℝ)) := by
  sorry

end OMA.S_oeis_a135406_c2
