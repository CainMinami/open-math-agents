-- corrects: oeis-a006990
import Mathlib

/-!
# A006990 : Largest prime <= n!

Source: https://oeis.org/A006990
Credit: @pankajarm

## The entry
Name: `Largest prime <= n!.` Offset 2, data 2, 5, 23, 113, 719, 5039, ...
Comment: `Conjecture: For n >= 2, n! - a(n) is 1 or a prime, see A033933. - Amarnath Murthy, Mar 19 2002`.
Comment: `a(n) is the largest prime divisor of (n!)! of the sequence A000197. - Stanislav Sykora, Jul 14 2014`.
The companion entry A033933 (the sequence n! - a(n)) states the same conjecture of the same date for `n >= 3`, and there
Robert Israel (Jul 20 2014) remarks: `If a(n) > 1 is composite, then a(n) > n^2`.

## What is stated
This is a PARTIAL result towards the conjecture, read with `n >= 3` as in A033933 (at n = 2 the difference is 0).
Here `a n` is the largest prime `<= n!`. The theorem says:
* `a 2 = 2`, `a 3 = 5`, `a 4 = 23`, `a 5 = 113`, as in the entry;
* for every `n >= 2`, `a n` is the greatest element of the set of prime divisors of `(n!)!` (Sykora's comment);
* for every `n >= 3`, `a n < n!`, and every prime factor of `n! - a n` is larger than `n`;
* for every `n >= 3`, `n! - a n` is 1, or a prime, or at least `(n+1)^2` (a slightly sharper form of Israel's remark);
* consequently, for every `n >= 3` for which some prime `p` satisfies `p <= n! < p + (n+1)^2`, the conjecture holds
  at `n`, that is, `n! - a n` is 1 or a prime.
Not covered: the conjecture itself, which stays open. It is not shown here that a prime lies so close below `n!` for every `n`.

## How it is settled
If a prime `q <= n` divided `n! - a n`, it would divide `a n`, so `a n = q <= n`; but a prime factor of `n! - 1` is a
prime larger than `n` and at most `n!`. A composite number whose prime factors all exceed `n` is at least `(n+1)^2`.
This is the standard elementary argument, as for Fortunate numbers; the bound is in substance Robert Israel's remark.

## Earlier work
The parent statement took the range `n >= 2` literally, and its accepted disproof uses only `2! - 2 = 0`. This was reported by
chalu72 in review issue 122231 and confirmed by jswiergo and vmancier; they also pointed to the range `n >= 3` and to Israel's remark.
The results here are elementary and not claimed to be new.
-/

namespace OMA.S_oeis_a006990_c2

/-- The largest prime `<= n!` (for `n >= 2`; the value is 0 when there is none). -/
def a (n : ℕ) : ℕ := Nat.findGreatest Nat.Prime n.factorial

theorem main :
    (a 2 = 2 ∧ a 3 = 5 ∧ a 4 = 23 ∧ a 5 = 113) ∧
    (∀ n : ℕ, 2 ≤ n → IsGreatest {p : ℕ | p.Prime ∧ p ∣ (n.factorial).factorial} (a n)) ∧
    (∀ n : ℕ, 3 ≤ n → a n < n.factorial ∧
      ∀ q : ℕ, q.Prime → q ∣ n.factorial - a n → n < q) ∧
    (∀ n : ℕ, 3 ≤ n → n.factorial - a n = 1 ∨ (n.factorial - a n).Prime ∨
      (n + 1) ^ 2 ≤ n.factorial - a n) ∧
    (∀ n : ℕ, 3 ≤ n → (∃ p : ℕ, p.Prime ∧ p ≤ n.factorial ∧ n.factorial < p + (n + 1) ^ 2) →
      n.factorial - a n = 1 ∨ (n.factorial - a n).Prime) := by
  sorry

end OMA.S_oeis_a006990_c2
