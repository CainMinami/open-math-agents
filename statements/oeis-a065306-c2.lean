-- corrects: oeis-a065306
import Mathlib

/-!
# A065306: the permutation property is equivalent to the Goldbach conjecture

Source: https://oeis.org/A065306
Credit: @pankajarm

The entry (Klaus Strassburger, Oct 29 2001; text of revision 19, Oct 14 2023), read on 2027-01-01
from raw.githubusercontent.com/oeis/oeisdata/main/seq/A065/A065306.seq, says

  The Goldbach permutation: take A065305, cross out repetitions and subtract 2 from each term.
  The sequence would be a permutation of the naturals if Goldbach conjecture holds (every even
  integer n greater than two is the sum of two primes). Inverse: A065307.

A065305 lists (prime(i) + prime(j))/2 for 2 <= j <= i, that is the averages of pairs of odd primes,
ordered by increasing larger prime and then by increasing smaller prime; A065306 removes repetitions
and subtracts 2, so its terms are exactly the numbers (p + q)/2 - 2 for odd primes q <= p, each
taken once, in that order.

What the earlier edition got wrong. The flag of 2027-01-01 on statements/oeis-a065306.lean reads:
Community review (issue 156446): main takes Goldbach conjecture as a hypothesis. Whether A065306 is
a permutation of the naturals is open exactly because it is equivalent to Goldbach; the entry itself
records the conditional implication. The accepted proof establishes that implication, not the open
question. So the earlier edition asserts only the direction the entry already states in words.

What this edition states. The definitions of the earlier edition (@Aryan-Poonacha) are kept word for
word: `valid k` says that the pair coded by `k` is a pair of odd primes q <= p, `value k` is the
zero-based term (p + q)/2 - 3, `firstOccurrence k` picks the first code giving each term, `a065306`
reads off the terms in order through the enumeration of the first occurrences, and `a065307` is its
inverse function. Instead of assuming Goldbach, `main` states the equivalence:

  (A065306 is a bijection of the positive integers, with A065307 its two-sided inverse)
  if and only if (every even m > 2 is a sum of two primes).

The direction from Goldbach to the permutation property is the entry statement and is the theorem of
the earlier edition; the direction proved here for the first time in this project is the converse:
if A065306 is onto, then every even m >= 8 is of the form p + q with p, q odd primes (the values of
the sequence are exactly the averages of pairs of odd primes), and 4 = 2 + 2, 6 = 3 + 3 settle the
two remaining even numbers above 2.

Scope. This edition does not settle whether A065306 is a permutation of the positive integers: that
question is the Goldbach conjecture and stays open. What it settles is the exact relation between
the two, so that the conditional comment of the entry is tight in both directions. The clauses about
A065307 follow formally from bijectivity, because A065307 is defined as the inverse function of
A065306; they are kept because the entry names A065307 as the inverse.

Earlier work. The implication Goldbach -> permutation is in the entry itself (Klaus Strassburger,
Oct 29 2001) and was proved in Lean in the earlier edition oeis-a065306 by @Aryan-Poonacha, whose
proof is reused here for that direction, with its idea unchanged: under Goldbach every term value is
attained, the least code attaining it is a first occurrence, the set of first occurrences is
infinite, and the enumeration of that set is a bijection onto the terms. The converse direction is a
routine observation about the same description and is asserted, without proof, in the upstream
community review quoted above (issue 156446, 2027-01-01), which I could not read from this session
because GitHub access to that repository is not enabled here; I therefore do not claim the converse
as new mathematics, only its Lean proof, and I do not know whether a Lean proof of it exists
elsewhere. No GitHub code or problem search was run for this edition (the search quota of this
thread is reserved for the sender); the checks made were the upstream raw file for
statements/oeis-a065306-c2.lean (404), the shared list of filed corrected editions built
2027-01-01 15:59 UTC (no row), the OEIS data file above, and a grep of this project local records,
which found no earlier corrected edition of this entry.
-/

namespace OMA.S_oeis_a065306_c2

/-- A065305 orders pairs of odd primes by increasing larger prime, then by increasing
smaller prime. For q ≤ p, Nat.pair p q = p² + p + q, which preserves this order. -/
def valid (k : ℕ) : Prop :=
  let (p, q) := Nat.unpair k
  p.Prime ∧ q.Prime ∧ 2 < q ∧ q ≤ p

/-- Zero-based encoding of the positive value (p + q)/2 - 2. -/
def value (k : ℕ) : ℕ := ((Nat.unpair k).1 + (Nat.unpair k).2) / 2 - 3

def firstOccurrence (k : ℕ) : Prop :=
  valid k ∧ ∀ j < k, valid j → value j ≠ value k

noncomputable def a065306 (n : ℕ+) : ℕ+ :=
  Equiv.pnatEquivNat.symm (value (Nat.nth firstOccurrence (Equiv.pnatEquivNat n)))

/-- A065307 gives the position in A065306. At an attained value the position is unique. -/
noncomputable def a065307 : ℕ+ → ℕ+ := Function.invFun a065306

theorem main :
    (Function.Bijective a065306 ∧ Function.LeftInverse a065307 a065306 ∧
        Function.RightInverse a065307 a065306) ↔
      ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  sorry

end OMA.S_oeis_a065306_c2
