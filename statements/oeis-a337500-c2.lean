-- corrects: oeis-a337500
import Mathlib

/-!
# A337500: the ballot sequences themselves, and Mathar's recurrence for their number

Source: https://oeis.org/A337500
Credit: the earlier edition of this problem is by @agchua; this edition keeps its statement of
Mathar's recurrence unchanged and adds the objects the entry names.

## The entry

A337500 is named: a(n) is the number of ballot sequences of length n tied or won by at most 3
votes. Its comments add: also the number of n-step walks on a path graph ending within 3 steps of
the origin; also the number of monotonic paths of length n ending within 3 steps of the diagonal.
R. J. Mathar (Sep 27 2020) conjectured in the formula section, verbatim:
  Conjecture: D-finite with recurrence -(n+3)*(n-4)*a(n) +2*(n^2-2*n-11)*a(n-1) +4*(n-1)^2*a(n-2)
  -8*(n-1)*(n-2)*a(n-3)=0.

## The objects

A vote sequence of length n is an element of {+1,-1}^n, one entry per vote, recorded here as a
function `Fin n -> Bool` with `true` standing for a vote for the first candidate; its `margin` is
the integer sum of those +1 and -1 entries, that is, the lead of the first candidate at the end.
The entry counts the sequences that end tied or won by at most 3 votes in either direction, so
`counted n` collects the sequences with `|margin| <= 3` and `N n` is their number. Both candidates
count: the margin is bounded in absolute value, and nothing is asked of the intermediate tallies.
This reading, and not a reading that also demands every partial sum be nonnegative, is what the
entry's own terms record -- a(1) = 2, a(2) = 4, a(3) = 8, a(4) = 14 -- and it is the reading of the
entry's comment about walks on a path graph ending within 3 steps of the origin, which bounds the
distance from the origin on both sides. (The problem as posed on the site glosses the name with an
extra clause demanding that the partial sums all be nonnegative; with that clause the count would
begin 1, 1, 2, 3, 5, 9, 14, 28, which contradicts the entry's data from a(1) on. The gloss is
therefore not the entry's sequence, and this edition states the count the entry lists.)

## What is stated

`a n` is the earlier edition's arithmetic definition: the sum of binomial(n,k) over the k in 0..n
with |n - 2k| <= 3, written without subtraction as n <= 2k+3 and 2k <= n+3. Part (i) says that the
number of ballot sequences of length n that end tied or won by at most 3 votes is exactly `a n`,
which is the clause the entry's name supplies and the earlier edition left out. Part (ii) is the
earlier edition's statement of Mathar's recurrence, over the integers, for every n >= 3 -- the
range in which all four indices are terms -- repeated here word for word.

## Conventions

The empty sequence (n = 0) has margin 0 and is counted, so N 0 = 1, which is the entry's term at
its offset 0. The margin is an integer, so `|margin w| <= 3` is an inequality in the integers and
allows a margin of -3 as well as 3.

## Earlier work

The terms, the name, the two comments and the conjecture are the OEIS entry's (A337500, and
Mathar's formula line of Sep 27 2020). The arithmetic definition `a` and the statement of the
recurrence are @agchua's earlier edition of this problem. The enumeration of the named objects,
the identification of their number with `a n`, and the disclosure about the site's gloss are this
edition's. No public Lean formalisation of either part was found.
-/

namespace OMA.S_oeis_a337500_c2

/-- A vote sequence of length `n`: one Bool per vote, `true` for the first candidate. -/
abbrev Ballot (n : ℕ) := Fin n → Bool

/-- The final lead of the first candidate: the sum of the sequence read as +1 and -1 votes. -/
def margin {n : ℕ} (w : Ballot n) : ℤ := ∑ i, if w i = true then 1 else -1

/-- The vote sequences of length `n` that end tied or won by at most 3 votes. -/
def counted (n : ℕ) : Finset (Ballot n) := Finset.univ.filter fun w => |margin w| ≤ 3

/-- Their number. -/
def N (n : ℕ) : ℕ := (counted n).card

/-- A337500 as the earlier edition defines it: the sum of binomial(n,k) over the k with
|n - 2k| <= 3. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if n ≤ 2 * k + 3 ∧ 2 * k ≤ n + 3 then n.choose k else 0

/-- (i) The number of ballot sequences of length n that end tied or won by at most 3 votes is
`a n`; (ii) Mathar's conjectured recurrence holds for every n >= 3. -/
theorem main :
    (∀ n : ℕ, N n = a n) ∧
    (∀ n : ℕ, 3 ≤ n →
      -((n : ℤ) + 3) * ((n : ℤ) - 4) * a n + 2 * ((n : ℤ) ^ 2 - 2 * n - 11) * a (n - 1)
        + 4 * ((n : ℤ) - 1) ^ 2 * a (n - 2) - 8 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * a (n - 3) = 0) := by
  sorry

end OMA.S_oeis_a337500_c2
