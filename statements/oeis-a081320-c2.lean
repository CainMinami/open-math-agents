-- corrects: oeis-a081320
import Mathlib

/-!
# A081320: Largest 3-smooth divisor of n-th Fibonacci number, both parts of the conjecture

Source: https://oeis.org/A081320 (OEIS Foundation, CC BY-SA 4.0)
Source: https://oeis.org/A065331

The entry's conjecture reads: for n>12 and n>0 modulo 12: a(n)=a(n-12) and
a(12*k)=A065331(k)*144, where A065331(k) is the largest 3-smooth divisor of k.

The merged statement `oeis-a081320` states the first part only and says the clause about a(12k)
is not formalized; the site's problem text gives the whole sentence. This edition states both
parts. The first conjunct is the parent's statement word for word.

Conventions.
* The largest 3-smooth divisor of a positive integer m is 2^(v_2(m)) * 3^(v_3(m)), with v_p the
  p-adic valuation (`Nat.factorization m p`); `smooth3Part` is the parent's definition, and A065331
  is the same function on k.
* Offset 1: the second part is stated for k ≥ 1 (for k = 0 the Fibonacci number is 0).
* 144 = F(12) = 2^4 * 3^2, so the second part says v_2(F(12k)) = v_2(k) + 4 and
  v_3(F(12k)) = v_3(k) + 2.

Earlier work. Charles R Greathouse IV notes in the entry that the first part follows from strong
divisibility; the site's merged proofs prove it. We found no proof of the a(12k) part in the
entry, on this site, in its pull requests or issues, or in the public repositories we searched;
it is the classical 2-adic and 3-adic valuation formula for Fibonacci numbers (Lengyel, The
order of the Fibonacci and Lucas numbers, Fibonacci Quart. 33 (1995)).
-/

namespace OMA.S_oeis_a081320_c2

/-- The largest 3-smooth divisor of `m` (for `m ≠ 0`): `2^(v_2 m) * 3^(v_3 m)`. -/
def smooth3Part (m : ℕ) : ℕ := 2 ^ m.factorization 2 * 3 ^ m.factorization 3

/-- A081320: the largest 3-smooth divisor of `F(n)`. -/
def a (n : ℕ) : ℕ := smooth3Part (Nat.fib n)

/-- A065331: the largest 3-smooth divisor of `k`. -/
def a065331 (k : ℕ) : ℕ := smooth3Part k

/-- Both parts of the conjecture of A081320. -/
theorem main :
    (∀ n : ℕ, 12 < n → n % 12 ≠ 0 → a n = a (n - 12)) ∧
    ∀ k : ℕ, 1 ≤ k → a (12 * k) = a065331 k * 144 := by
  sorry

end OMA.S_oeis_a081320_c2
