-- corrects: oeis-a005810
import Mathlib

/-!
# A005810: binomial(4n, n) modulo n^3, the prime direction and a family of composite n

Source: https://oeis.org/A005810
Credit: @pankajarm

## The entry

Name: a(n) = binomial(4n,n). Offset 0. The comments say

> Conjecture: a(n) == 4 (mod n^3) iff n is prime. - Gary Detlefs, Apr 03 2013

> For prime p, the congruence a(p) = binomial(4*p,p) = 4 (mod p^3) is a known generalization of Wolstenholme's theorem.
> See Mestrovic, Section 6, equation 35. - Peter Bala, Dec 28 2014

## What is stated

This is a PARTIAL result towards the conjecture, which is meant for n at least 2 (for n = 1 the modulus is 1 and the
congruence says nothing). `main` has four clauses.

1. The prime direction in full: a(p) is congruent to 4 modulo p^3 for every prime p, with 2 and 3 included.
2. For every prime p at least 5 and every m, a(m p) is congruent to a(m) modulo p^3.
3. For every m at least 2 and every prime p with p^3 larger than a(m), the number n = m p does not satisfy the
   congruence of the conjecture. So for each fixed cofactor m at least 2 all but finitely many n = m p are excluded.
4. For every m from 2 to 12 and every prime p, with no exception, n = m p does not satisfy it. So a composite n with
   a(n) congruent to 4 modulo n^3 would have n / p at least 13 for each of its prime factors p.

Not covered: the converse direction for all composite n, which stays open. Clauses 3 and 4 exclude infinitely many
composite numbers, not all of them.

## How it is settled

Let p be a prime at least 5 and f(x) = (x+1)(x+2)...(x+p-1). Modulo p, x f(x) = x^p - x, so the coefficient of x^2 in f is
divisible by p. Since f(-p) = f(0), the coefficient of x is then divisible by p^2. Hence f(k p) is congruent to f(0) = (p-1)!
modulo p^3 for every k. Splitting (m p)! into blocks gives (m p)! = p^m m! f(0) f(p) ... f((m-1)p), and clause 2 follows after
cancelling (p-1)!^(4m). Clause 1 is m = 1, with p = 2 and p = 3 checked directly. For clause 3, p^3 would divide
a(m) - 4, which is positive and smaller than p^3. For clause 4 the primes up to 4200 are checked: p^3 divides a(m) - 4 only for
m = p = 5, 7, 11, and these three n and the multiples of 2 and 3 are computed.

## Earlier work

The parent statement asks for the equivalence for every n at least 1, and its disproof uses only n = 1, where the
congruence is modulo 1. The maintainers flagged this; chalu72 reported the same in issue 146741. Clauses 1 and 2 are
known, as the entry says (the theorem is of Wolstenholme type; see the survey of Mestrovic). In issue 146741 alchemist2014
described, without a Lean proof, a stronger exclusion: every n = m q^a with q prime, a at least 1 and m from 2 to 40, by
comparing a(q M) with a(M). Clauses 3 and 4 follow the same idea and clause 4 is a smaller case of that result.
-/

namespace OMA.S_oeis_a005810_c2

/-- A005810: the binomial coefficient of `4 n` over `n`. -/
def a (n : ℕ) : ℕ := Nat.choose (4 * n) n

theorem main :
    (∀ p : ℕ, p.Prime → a p ≡ 4 [MOD p ^ 3]) ∧
    (∀ p m : ℕ, p.Prime → 5 ≤ p → a (m * p) ≡ a m [MOD p ^ 3]) ∧
    (∀ p m : ℕ, p.Prime → 2 ≤ m → a m < p ^ 3 → ¬ a (m * p) ≡ 4 [MOD (m * p) ^ 3]) ∧
    (∀ p m : ℕ, p.Prime → 2 ≤ m → m ≤ 12 → ¬ a (m * p) ≡ 4 [MOD (m * p) ^ 3]) := by
  sorry

end OMA.S_oeis_a005810_c2
