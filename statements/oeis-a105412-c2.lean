-- corrects: oeis-a105412
import Mathlib

/-!
# A105412 : Primes p = prime(k) such that both p+2 and prime(k+5)-2 are prime numbers

Source: https://oeis.org/A105412
Credit: @pankajarm

## The entry
Name: `Primes p = prime(k) such that both p+2 and prime(k+5)-2 are prime numbers.` Offset 1, data 5, 41, 179, 197, 281, ...
Comment (Cino Hilliard, May 02 2005): `Conjecture: There are infinitely many primes p(k) such that p(k)+2 and p(k+m)-2
are both primes for all m > 1.`

## What is stated
This is a PARTIAL and CONDITIONAL result on the conjecture, read as: for each fixed shift `m` there are infinitely many
such `k`. Here `P k` is the k-th prime counted from 0 (so `P 0 = 2`), and `Hits m` is the set of `k` for which
`P k + 2` and `P (k+m) - 2` are both prime; the entry is the case `m = 5`. The theorem says:
* `P 2 = 5` and `P 12 = 41` belong to hits for `m = 5`, as in the entry;
* for the shift `m = 2` the only hit is `P 1 = 3`, so that shift has to be left out of the conjecture;
* if for a single `m` there are infinitely many hits, then there are infinitely many twin primes;
* if the prime tuples conjecture `PrimeTuples` is true, then there are infinitely many hits for every `m >= 3`, so in
  particular the entry's sequence is infinite.
`PrimeTuples` is Dickson's conjecture of 1904 in the special case of linear forms `a*t + b` with one common `a >= 1`:
if for every prime `q` some `t` makes none of the numbers `a*t + b` (`b` in a finite set `B`) divisible by `q`, then
there are infinitely many `t` for which all these numbers are prime. It is a hypothesis of the last clause only. It is
unproved and nothing is claimed about it.
Not covered: an unconditional proof for any `m >= 3`. By the third clause it would settle the twin prime conjecture.

## How it is settled
For `m = 2` a hit forces three primes `p, p+2, p+4`, one of which is divisible by 3. For `m >= 3` take `L = (m+2)!` and the
m+1 offsets `0, 2, 2L, 3L, ..., (m-2)L, mL, mL+2`. They do not cover all residues modulo any prime. By the Chinese
remainder theorem one prescribes a large prime factor for `n + x` at every other offset `x < mL+2`. Dickson's conjecture
then gives infinitely many `n` for which the numbers `n + offset` are exactly m+1 consecutive primes, beginning and ending
with a twin pair. This is the standard argument for consecutive primes with prescribed gaps.

## Earlier work
The parent statement took the range `m > 1` literally, and its accepted disproof (by owmur) uses only `m = 2`. This was
reported by Hermessz in review issue 183357 and confirmed by jwiedeman and jswiergo. They also give the argument for
`m = 2` and note that a positive answer would give infinitely many twin primes, and that the case `m >= 3` follows from the
prime k-tuples conjecture. The last implication is carried out here.
-/

namespace OMA.S_oeis_a105412_c2

/-- The k-th prime, counted from 0. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- The indices `k` such that `P k + 2` and `P (k+m) - 2` are both prime. -/
def Hits (m : ℕ) : Set ℕ := {k | (P k + 2).Prime ∧ (P (k + m) - 2).Prime}

/-- The prime tuples conjecture in arithmetic progressions (a special case of Dickson's conjecture). -/
def PrimeTuples : Prop :=
  ∀ a : ℕ, 0 < a → ∀ B : Finset ℕ,
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ b ∈ B, ¬ q ∣ a * t + b) →
    {t : ℕ | ∀ b ∈ B, (a * t + b).Prime}.Infinite

theorem main :
    (P 2 = 5 ∧ 2 ∈ Hits 5 ∧ P 12 = 41 ∧ 12 ∈ Hits 5) ∧
    Hits 2 = {1} ∧
    (∀ m : ℕ, (Hits m).Infinite → {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite) ∧
    (PrimeTuples → ∀ m : ℕ, 3 ≤ m → (Hits m).Infinite) := by
  sorry

end OMA.S_oeis_a105412_c2
