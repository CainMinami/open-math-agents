-- corrects: oeis-a247937
import Mathlib

/-!
# When m + n divides u(m) + u(n) for a Lucas sequence u (OEIS A247937)

Source: OEIS A247937, comments, Sep 27 2014: "Conjecture: Let A be any integer not congruent to 3
modulo 6. Define u(0) = 0, u(1) = 1, and u(n+1) = A*u(n) + u(n-1) for n > 0. Then, for any integer n
> 0, there are infinitely many positive integers m such that m + n divides u(m) + u(n)." Also
Conjecture 4.4 of arXiv:1309.1679v9.

**What was wrong.** The earlier file copied the printed range of A, and that range contains A = 0.
For A = 0 the sequence is 0, 1, 0, 1, ..., so for odd n the sum u(m) + u(n) is 1 or 2 and only
finitely many m can work. The accepted disproof uses only this value.

**What changed.** The hypothesis A ≠ 0 is added. This is a repair of the printed sentence: the
source does not exclude A = 0, but the claim is false there for a trivial reason.

Notes.
* A = 1 gives the Fibonacci numbers, the case of the entry.
* Negative A are allowed, as in the source ("any integer").
* Checked by computer: for 0 < |A| <= 60 with A not congruent to 3 modulo 6, and for n <= 40, there
  is always such an m between 200 and 400000. So no second exception of the kind of A = 0 shows up.
-/

namespace OMA.S_oeis_a247937_c2

/-- The sequence `u(0) = 0`, `u(1) = 1`, `u(n+1) = A*u(n) + u(n-1)`. -/
def u (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => A * u A (n + 1) + u A n

/-- **Conjecture (A247937), for `A ≠ 0`.** If `A` is not congruent to `3` modulo `6`, then for
every `n > 0` there are infinitely many `m > 0` such that `m + n` divides `u(m) + u(n)`. -/
theorem main :
    ∀ A : ℤ, A ≠ 0 → ¬ A ≡ 3 [ZMOD 6] → ∀ n : ℕ, 0 < n →
      {m : ℕ | 0 < m ∧ ((m + n : ℕ) : ℤ) ∣ u A m + u A n}.Infinite := by
  sorry

end OMA.S_oeis_a247937_c2
