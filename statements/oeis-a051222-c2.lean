-- corrects: oeis-a051222
import Mathlib

/-!
# A051222 : Numbers k such that the Bernoulli number B_k has denominator 6, four claims of the entry

Source: https://oeis.org/A051222
Credit: @pankajarm

## The entry

Name: "Numbers k such that Bernoulli number B_{k} has denominator 6." The comments used here:

(A) "Alternative definition: let D(m) = set of divisors of m; sequence gives n such that the set
1 + D(n) contains only two primes, 2 and 3." (Labos Elemer, Jun 24 2002; "This is a consequence of
the von Staudt-Clausen theorem", N. J. A. Sloane, Jan 04 2004)

(B) "Rado showed that for a given Bernoulli number B_n there exist infinitely many Bernoulli numbers
B_m having the same denominator. As a special case, if n = 2p where p is an odd prime p == 1 (mod 3),
then the denominator of the Bernoulli number B_n equals 6." (Bernd C. Kellner, Mar 21 2018)

(C) "Except for 2, all terms are even nontotient numbers." (Labos Elemer, in the cross references)

## What is stated

This is BACKGROUND: claims that the entry itself makes, proved from its name, that is from the reduced
denominator of Mathlib's `bernoulli k`.

1. For every `k ≥ 1`, `B_k` has denominator 6 exactly when the set of primes of the form `d + 1`
   with `d` a divisor of `k` is `{2, 3}`. This is (A).
2. For every `n ≥ 2` there are infinitely many `m` such that `B_m` and `B_n` have the same
   denominator. This is the first sentence of (B). The case `n = 1` is left out since it is
   an exception (`B_1 = -1/2`, and no other Bernoulli number has denominator 2; this remark is not part
   of the theorem).
3. For every prime `p` with `p ≡ 1 (mod 3)`, `B_(2p)` has denominator 6.
4. If `B_k` has denominator 6 and `k ≠ 2`, then `k` is even and is not a value of Euler's
   function. This is (C).

Not covered: Forberg's conjecture of Apr 07 2025 about primes `(p + q^b)/2`, which is the subject of
the parent, and the statements about the proportion of denominators equal to 6.

## How it is settled

The von Staudt-Clausen theorem, which is in Mathlib, says that for even `k ≥ 2` the number `B_k` differs
by an integer from `- ∑ 1/p`, over the primes `p` with `p - 1 ∣ k`. A prime in that set other than 2 and 3
would divide the denominator, which gives clause 1. For clause 2 and even `n`, take a prime `p ≡ 1`
modulo the product of all `d + 1` with `d ∣ n`. Then `d + 1` is a proper divisor of `d p + 1`, so `n p`
gives the same primes as `n` and the two Bernoulli numbers differ by an integer. For odd `n ≥ 3` all
values are 0. In clause 4, if `φ(m) = k` then every prime factor of `m` is 2 or 3, and `4 ∤ k`, `6 ∤ k`
because 5 and 7 are excluded, so `m ∣ 12` and `k ≤ 2`.

## Earlier work

The parent `statements/oeis-a051222.lean` formalizes Forberg's conjecture with only one half of the
property he describes, so that it fails at `b = 4` for a reason unrelated to his claim. This was
reported in issue 129844 by dereksix and confirmed by jswiergo, bdharris26 and eltociear. In that issue
bdharris26 gave a corrected reading together with a Lean proof of one direction, so that work is not
repeated here. The four claims proved here are known (Rado; Kellner; Labos and Sloane in the entry).
-/

namespace OMA.S_oeis_a051222_c2

/-- `k` is a term of A051222: the reduced denominator of the Bernoulli number `B_k` is 6. -/
def IsTerm (k : ℕ) : Prop := (bernoulli k).den = 6

theorem main :
    (∀ k : ℕ, 1 ≤ k →
      (IsTerm k ↔ {p : ℕ | p.Prime ∧ ∃ d : ℕ, d ∣ k ∧ p = d + 1} = {2, 3})) ∧
    (∀ n : ℕ, 2 ≤ n → {m : ℕ | (bernoulli m).den = (bernoulli n).den}.Infinite) ∧
    (∀ p : ℕ, p.Prime → p % 3 = 1 → IsTerm (2 * p)) ∧
    (∀ k : ℕ, IsTerm k → k ≠ 2 → Even k ∧ ∀ m : ℕ, Nat.totient m ≠ k) := by
  sorry

end OMA.S_oeis_a051222_c2
