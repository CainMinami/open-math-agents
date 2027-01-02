-- corrects: oeis-a307740
import Mathlib

/-!
# A307740: numbers k dividing lcm(tau(k), sigma(k)); the multiply-perfect conjecture and the terms with two prime factors

Source: https://oeis.org/A307740
Credit: corrected version by @pankajarm (former edition by @agchua).

**The entry.** A307740 (offset 1, Jaroslav Krizek, Apr 26 2019): Numbers k such that k divides
lcm(tau(k), sigma(k)). Data 1, 2, 6, 12, 24, 28, 40, 84, 120, 252, 360, 496, ...
Comment: Conjecture: multiply-perfect numbers (A007691) are terms.

**The slip.** The former edition stated only the conjecture, which follows in one line from
sigma(k) | lcm(tau(k), sigma(k)); nothing about the terms themselves was settled.

**What is stated.** `tau` and `sigma` are the number and the sum of the divisors, `IsTerm k`
says k >= 1 and k divides lcm(tau(k), sigma(k)). `main` proves: (1) the conjecture (the former
edition's conjunct, kept with credit); (2) a prime power p^e is a term if and only if it is 1 or
2; (3) a product p*q of two distinct primes is a term if and only if it is 6. Hence the terms
that are prime powers or products of two distinct primes are exactly 1, 2 and 6.
The idea: sigma(p^e) is prime to p, so p^e would have to divide tau(p^e) = e + 1.

This is a partial answer: it settles the terms among prime powers and products of two distinct
primes; the terms with other factorizations (12, 24, 28, ...) are not covered.

**Earlier work.** The former edition (statement by @agchua, proof on main) proves conjunct (1).
No Lean proof of (2) or (3) was found (the entry's links, the site's review files, our lists of
other pairs).
-/

namespace OMA.S_oeis_a307740_c2

/-- tau(k) = A000005(k), the number of divisors of k. -/
def tau (k : ℕ) : ℕ := (Nat.divisors k).card

/-- sigma(k) = A000203(k), the sum of the divisors of k. -/
def sigma (k : ℕ) : ℕ := ∑ d ∈ Nat.divisors k, d

/-- k is a term of A307740. -/
def IsTerm (k : ℕ) : Prop := 1 ≤ k ∧ k ∣ Nat.lcm (tau k) (sigma k)

theorem main :
    (∀ k : ℕ, 1 ≤ k → k ∣ sigma k → IsTerm k) ∧
    (∀ p e : ℕ, p.Prime → (IsTerm (p ^ e) ↔ p ^ e = 1 ∨ p ^ e = 2)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → (IsTerm (p * q) ↔ p * q = 6)) := by
  sorry

end OMA.S_oeis_a307740_c2
