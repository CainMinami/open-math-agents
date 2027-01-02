-- corrects: oeis-a161795
import Mathlib

/-!
# A161795 : multiplicities of the record prime gaps in A161794

Source: https://oeis.org/A161795
Credit: @pankajarm

## The entry
Name: `The multiplicity of successive elements of sequence A005250 (increasing prime gaps) as they occur in A161794, the largest
prime gap less than (n+1)^2.` Offset 1, data 1, 1, 2, 4, 2, 12, 7, 3, 3, 61, 28, 15, ...
Example: `A161794 begins 1, 2, 4, 4, 6, 6, 6, 6, ... that is, 1 one, 1 two, 2 four, 4 six, ... so this sequence begins 1, 1, 2, 4, ...`
Comment: `Sequence A161794 suggests the size of prime gaps grows slower than the size of square intervals, lending credence to
Legendre's conjecture.`

## What is stated
This is BACKGROUND: an exact formula for all the multiplicities, from the definition in the name. The entry itself
contains no formula. `Consec p q` says that `p < q` are consecutive primes. `Record p q` says moreover that every gap between
consecutive primes that ends before `q` is smaller than `q - p`, so the numbers `q - p` for the record pairs are the terms of A005250.
`largestGap n` is A161794(n), the largest gap between consecutive primes `p < q < (n+1)^2`, and `mult v` is the number of `n >= 1`
with `largestGap n = v`. The theorem says:
* the gaps 1, 2, 4, 6 have the multiplicities 1, 1, 2, 4, as in the entry;
* for every `n >= 1`, the value `largestGap n` is the gap of a record pair, that is, a term of A005250;
* after every record pair `(p, q)` there is a next one `(p', q')`;
* if `(p, q)` and `(p', q')` are record pairs that follow each other, then the gap `q - p` occurs in A161794 for only finitely many `n`,
  and its multiplicity is `floor(sqrt q') - floor(sqrt q)`.
For example the record pairs (113, 127) and (523, 541) give 23 - 11 = 12 for the gap 14.
A separate computation with the record pairs below 3000000 reproduces the first 20 terms of the data; only the four values above are
part of the theorem.
Convention: if two record pairs lie so close together that the formula gives 0, the multiplicity of the first is 0 here. The entry does
not say whether such a term would be listed or skipped.
Not covered: the comment on the growth of prime gaps and Legendre's conjecture, both of which are open.

## How it is settled
For `q < (n+1)^2 <= q'` the largest gap below `(n+1)^2` is `q - p`: a larger gap ending before `q'` would give a record
pair between the two. For smaller `n` the largest gap is smaller, for larger `n` it is larger. The condition on `n` means
`floor(sqrt q) <= n < floor(sqrt q')`. A next record pair exists because prime gaps are unbounded (factorials).

## Earlier work
The parent statement only verified the first six terms of the data, with the record gaps typed in as numbers. This was reported by
CydeWeys in review issue 266880 and confirmed by Cameron-Lyons and eltociear. The argument here is elementary.
-/

namespace OMA.S_oeis_a161795_c2

/-- `p < q` are consecutive primes. -/
def Consec (p q : ℕ) : Prop := p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

/-- The gap between the consecutive primes `p < q` exceeds all gaps that end before `q`. -/
def Record (p q : ℕ) : Prop := Consec p q ∧ ∀ r s : ℕ, Consec r s → s < q → s - r < q - p

/-- `(p', q')` is the record pair that comes next after the record pair `(p, q)`. -/
def NextRecord (p q p' q' : ℕ) : Prop :=
  Record p q ∧ Record p' q' ∧ q < q' ∧ ∀ r s : ℕ, Record r s → q < s → q' ≤ s

/-- A161794: the largest gap between consecutive primes below `(n+1)^2`. -/
noncomputable def largestGap (n : ℕ) : ℕ :=
  sSup {g : ℕ | ∃ p q : ℕ, Consec p q ∧ q < (n + 1) ^ 2 ∧ g = q - p}

/-- How often the value `v` occurs in A161794, whose offset is 1. -/
noncomputable def mult (v : ℕ) : ℕ := Set.ncard {n : ℕ | 1 ≤ n ∧ largestGap n = v}

theorem main :
    (mult 1 = 1 ∧ mult 2 = 1 ∧ mult 4 = 2 ∧ mult 6 = 4) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, Record p q ∧ largestGap n = q - p) ∧
    (∀ p q : ℕ, Record p q → ∃ p' q' : ℕ, NextRecord p q p' q') ∧
    (∀ p q p' q' : ℕ, NextRecord p q p' q' →
      {n : ℕ | 1 ≤ n ∧ largestGap n = q - p}.Finite ∧
      mult (q - p) = Nat.sqrt q' - Nat.sqrt q) := by
  sorry

end OMA.S_oeis_a161795_c2
