-- corrects: oeis-a300657
import Mathlib

/-!
# A300657: the inequality a(n) >= A054024(n) and Robert Israel's formulas

Source: https://oeis.org/A300657
Credit: @pankajarm

A300657: a(n) = Sum_{d|n} sigma(d) mod d (offset 1).

The comments of the entry (read on 2027-01-01) say:

  a(n) >= A054024(n). Conjecture: a(n) = A054024(n) only for the noncomposite numbers A008578.
  a(p) = 1 for p = primes.
  a(n) = n for numbers: 4, 10, 294, 8388, 612018, 1037952, 3357600, ...
  n divides a(n) for numbers: 1, 4, 10, 294, 8388, 218088, 612018, 883386, 1037952, 3357600, ...
  From Robert Israel, Mar 11 2018: (Start)
  a(p*q) = 3+p+q if p < q are distinct primes and q>3.
  a(p^k) = (p^(k+1)-(1+k)*p + k)/(p-1)^2 if p is prime and k >= 0. (End)

Earlier edition. The edition oeis-a300657 (statement by Michael Siebert, @xor2k, pull request 6430;
proof by caa1982, pull request 7386, with shorter proofs by @FAZuH, pull request 58993, and
@NikolaACTesla, pull request 254880) states and proves the Conjecture only. Its docstring says that the
inequality a(n) >= A054024(n) is stated in the entry as a fact and is not formalized there; the other
claims above are not in it either. This edition keeps the definitions of that edition word for word
and states the inequality, a(p) = 1, and both of Israel's formulas.

This is a partial edition: the two lists of numbers with a(n) = n and with n dividing a(n) are search
results and are not stated.

Earlier work. The review entry of oeis-a300657 (open review, known) cites a Lean proof of the
Conjecture in the-omega-institute/trureturing (KrizekDivisorSigmaModNoncomposite.result, Sep 20); I
read that file: it proves the Conjecture only, not the formulas above. Israel gave the two formulas in
the entry without proof; they follow from sigma(p^j) mod p^j = (p^j - 1)/(p - 1) and
sigma(pq) = pq + p + q + 1. I found no earlier Lean proof of them.

Conventions:
* `sigma` is Mathlib's `ArithmeticFunction.sigma 1`, `mod` is `%` on `ℕ`, and `b n = A054024(n)`, as in
  the edition oeis-a300657.
* The inequality is stated for the offset n >= 1. Israel's prime power formula is stated in the
  rationals, for every prime p and every k >= 0, with the division written as in the entry.
-/

namespace OMA.S_oeis_a300657_c2

/-- `A054024(n) = sigma(n) mod n`. -/
def b (n : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 n % n

/-- `A300657(n) = Sum_{d | n} (sigma(d) mod d)`. -/
def a (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, ArithmeticFunction.sigma 1 d % d

/-- a(n) >= A054024(n), a(p) = 1, and Robert Israel's formulas for a(p*q) and a(p^k). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → b n ≤ a n) ∧
    (∀ p : ℕ, p.Prime → a p = 1) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → 3 < q → a (p * q) = 3 + p + q) ∧
    (∀ p k : ℕ, p.Prime →
      (a (p ^ k) : ℚ) = ((p : ℚ) ^ (k + 1) - (1 + k) * p + k) / ((p : ℚ) - 1) ^ 2) := by
  sorry

end OMA.S_oeis_a300657_c2
