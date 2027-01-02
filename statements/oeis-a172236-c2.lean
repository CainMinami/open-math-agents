-- corrects: oeis-a172236
import Mathlib

/-!
# A172236 : zeros in a period of A(n,k) = n A(n,k-1) + A(n,k-2) modulo an odd prime

Source: https://oeis.org/A172236
Credit: @pankajarm

## The entry
Name: 'Array A(n,k) = n*A(n,k-1) + A(n,k-2) read by upward antidiagonals, starting A(n,0) = 0,
A(n,1) = 1.'
Comment (Jianing Song, Jul 14 2018), where E(n,m) is the smallest l such that m divides A(n,l),
pi(n,m) is the Pisano period and z(n,m) = pi(n,m)/E(n,m): 'z(n,p) = 4 for odd primes p that are
divisible by n^2 + 4. For other odd primes p, z(n,p) = 4 if E(n,p) is odd; 1 if E(n,p) is even but
not divisible by 4; 2 if E(n,p) is divisible by 4; see the table below.' The table lists, by the
Legendre symbol ((n^2+4)/p) and p mod 8, the proportion of primes with z(n,p) = 1, 2, 4:
symbol 1, p = 1 mod 8: 1/6, 2/3, 1/6 (all conjectured); symbol 1, p = 5 mod 8: 1/2 (conjectured), 0,
1/2 (conjectured); symbol 1, p = 3, 7 mod 8: 1, 0, 0; symbol -1, p = 1, 5 mod 8: 0, 0, 1;
symbol -1, p = 3, 7 mod 8: 0, 1, 0.

## What is stated
This is a PARTIAL result: every entry of that table which is 0 or 1 is proved, for all primes of the
class, together with the rule for z and the divisibility statements for E(n,p). The fractions, which
are the conjectures of the entry, are not touched. 'p divisible by n^2+4' in the comment is read as 'p divides
n^2+4', as the context demands. `E n m` is the least `l > 0` with `m ∣ A n l`, and `pisano n m` is the least `l > 0`
with `A n (k + l) ≡ A n k` modulo `m` for all `k`. For every `n ≥ 1` and every odd prime `p`, `main` says
1. both minima exist, and the quotient z = pisano / E is 4 if `E n p` is odd, 1 if it is 2 modulo 4, and
   2 if it is divisible by 4 (written as `pisano = 4 E`, `pisano = E`, `pisano = 2 E`);
2. if `p` divides `n^2 + 4` then `E n p = p` and `pisano n p = 4 p`, so z = 4;
3. if `p` does not divide `n^2 + 4` and the Legendre symbol is 1, then `E n p` divides `p - 1`, and even
   `(p - 1) / 2` if `p = 1` modulo 4; z = 1 if `p = 3` modulo 4; and z is not 2 if `p = 5` modulo 8;
4. if the Legendre symbol is -1, then `E n p` divides `p + 1`, and even `(p + 1) / 2` if `p = 1`
   modulo 4; z = 4 if `p = 1` modulo 4, and z = 2 if `p = 3` modulo 4.

Not covered: the conjectured proportions 1/6, 2/3, 1/6, 1/2, 1/2 and the overall proportions derived from them;
the prime 2; prime powers and composite moduli; the remaining claims of the entry.

## How it is settled
Let `M` be the matrix with rows `n, 1` and `1, 0`, modulo `p`. Its power `M^k` is a scalar matrix exactly when `p`
divides `A n k`, and `det M = -1`. So `M^E` is a scalar `s` with `s^2 = (-1)^E`, and z is the order of
`s`. If `E = 2 e`, then `M^e` is not scalar and its square is, so its trace is 0 and
`s = -(-1)^e`. From `(2 M - n)^2 = n^2 + 4` and the Frobenius map, `(2 M - n)^p` is the Legendre symbol times
`2 M - n`, which gives `M^(p-1) = 1` or `M^(p+1) = -1`. These are standard facts on Lucas sequences.

## Earlier work
The parent states that each row is a strong divisibility sequence, a classical theorem which the entry
gives as a fact, and not the conjectured table (review issue 117321 by jswiergo, confirmed by guiwi and
tox5tox5, with a check by SvenMeyer).
-/

namespace OMA.S_oeis_a172236_c2

/-- The array of the entry: `A n 0 = 0`, `A n 1 = 1`, `A n (k+2) = n * A n (k+1) + A n k`. -/
def A (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => n * A n (k + 1) + A n k

/-- The positive indices `l` with `m ∣ A n l`. -/
def entries (n m : ℕ) : Set ℕ := {l : ℕ | 0 < l ∧ m ∣ A n l}

/-- E(n,m), the least positive index `l` with `m ∣ A n l`. -/
noncomputable def E (n m : ℕ) : ℕ := sInf (entries n m)

/-- The positive periods of row `n` modulo `m`. -/
def periods (n m : ℕ) : Set ℕ := {l : ℕ | 0 < l ∧ ∀ k : ℕ, A n (k + l) ≡ A n k [MOD m]}

/-- pi(n,m), the least positive period of row `n` modulo `m`. -/
noncomputable def pisano (n m : ℕ) : ℕ := sInf (periods n m)

/-- The rule for z = pisano / E, the case `p ∣ n^2 + 4`, and the two values of the Legendre symbol. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, [Fact p.Prime] → p ≠ 2 →
      IsLeast (entries n p) (E n p) ∧ IsLeast (periods n p) (pisano n p) ∧
      (E n p % 2 = 1 → pisano n p = 4 * E n p) ∧
      (E n p % 4 = 2 → pisano n p = E n p) ∧
      (E n p % 4 = 0 → pisano n p = 2 * E n p)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, [Fact p.Prime] → p ≠ 2 → p ∣ n ^ 2 + 4 →
      E n p = p ∧ pisano n p = 4 * p) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, [Fact p.Prime] → p ≠ 2 → ¬ p ∣ n ^ 2 + 4 →
      legendreSym p ((n : ℤ) ^ 2 + 4) = 1 →
      E n p ∣ p - 1 ∧ (p % 4 = 1 → E n p ∣ (p - 1) / 2) ∧
      (p % 4 = 3 → pisano n p = E n p) ∧ (p % 8 = 5 → pisano n p ≠ 2 * E n p)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, [Fact p.Prime] → p ≠ 2 → ¬ p ∣ n ^ 2 + 4 →
      legendreSym p ((n : ℤ) ^ 2 + 4) = -1 →
      E n p ∣ p + 1 ∧ (p % 4 = 1 → E n p ∣ (p + 1) / 2) ∧
      (p % 4 = 1 → pisano n p = 4 * E n p) ∧ (p % 4 = 3 → pisano n p = 2 * E n p)) := by
  sorry

end OMA.S_oeis_a172236_c2
