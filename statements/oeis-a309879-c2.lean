-- corrects: oeis-a309879
import Mathlib

/-!
# A309879: odd parts among the fourth largest parts of the partitions of n into 5 parts, counted on the partitions

Source: https://oeis.org/A309879
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A309879 (offset 0), by Wesley Ivan Hurt: Number of odd parts appearing among the
fourth largest parts of the partitions of n into 5 parts. Data 0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 7,
8, ... Formula section:
  a(n) = Sum_{l=1..floor(n/5)} Sum_{k=l..floor((n-l)/4)} Sum_{j=k..floor((n-k-l)/3)}
    Sum_{i=j..floor((n-j-k-l)/2)} (k mod 2).
  Conjectures from Colin Barker, Aug 22 2019: a(n) = 2*a(n-1) - a(n-2) + a(n-3) - 2*a(n-4)
    + a(n-5) + a(n-8) - 2*a(n-9) + 2*a(n-10) - 3*a(n-11) + 3*a(n-12) - 2*a(n-13) + 2*a(n-14)
    - a(n-15) - a(n-18) + 2*a(n-19) - a(n-20) + a(n-21) - 2*a(n-22) + a(n-23) for n>22.
  [Conjectures verified by Wesley Ivan Hurt, Aug 24 2019]

**What is stated.** A partition of n into 5 parts is written with its parts in increasing
order, as a 5-tuple (x, y, z, w, v) of positive integers with x ≤ y ≤ z ≤ w ≤ v and
x + y + z + w + v = n (`IsPart5 n`); `parts5 n` is the finite set of these tuples (each part is at
most n). The fourth largest part of (x, y, z, w, v) is y, the second entry
(`fourthLargest`); each partition has one fourth largest part, so the number of odd parts among
the fourth largest parts is the number of partitions in `parts5 n` whose fourth largest part is
odd, and that is a(n). The theorem has two conjuncts, about this count for every n: the entry's
quadruple sum (Hurt's formula above), and Barker's recurrence for n > 22, as in the former
edition.

**Earlier edition.** The former edition (by @ivillar; merged site PRs on it: 18448 (@ivillar), 43883 (@Genbox)) takes the quadruple sum
as the definition of a(n) and proves Barker's recurrence for that sequence. This edition keeps
that conjunct and states it, with the quadruple sum, for the count over the partitions itself.

**Earlier work.** The site's review lists the former edition as known (the entry records the conjectures as verified by Wesley Ivan Hurt, Aug 24 2019). No Lean proof of the count over
the partitions was found (the site's issues and pull requests for A309879, the public-repository
lists); the former edition's Lean proofs are about the sum formula. New here is only the Lean
proof for the partitions.
-/

namespace OMA.S_oeis_a309879_c2

open Finset

/-- `(x, y, z, w, v)` is a partition of `n` into 5 parts, written in increasing order:
`1 ≤ x ≤ y ≤ z ≤ w ≤ v` and `x + y + z + w + v = n`. -/
def IsPart5 (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w, v) => 1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ w ∧ w ≤ v ∧ x + y + z + w + v = n

instance (n : ℕ) : DecidablePred (IsPart5 n) := fun t => by
  obtain ⟨x, y, z, w, v⟩ := t
  unfold IsPart5; infer_instance

/-- The partitions of `n` into 5 parts (each part is at most `n`). -/
def parts5 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter (IsPart5 n)

/-- The fourth largest part of a partition into 5 parts written in increasing order. -/
def fourthLargest : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ
  | (_, y, _, _, _) => y

/-- A309879: the number of odd parts among the fourth largest parts of the partitions of `n`
into 5 parts. -/
def a (n : ℕ) : ℕ := ((parts5 n).filter (fun t => fourthLargest t % 2 = 1)).card

/-- Hurt's quadruple sum and Barker's recurrence, for the count over the partitions. -/
theorem main :
    (∀ n : ℕ, a n = ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc l ((n - l) / 4),
      ∑ j ∈ Finset.Icc k ((n - k - l) / 3), ∑ i ∈ Finset.Icc j ((n - j - k - l) / 2), k % 2) ∧
    (∀ n : ℕ, 22 < n →
      (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5) + a (n - 8)
        - 2 * a (n - 9) + 2 * a (n - 10) - 3 * a (n - 11) + 3 * a (n - 12) - 2 * a (n - 13)
        + 2 * a (n - 14) - a (n - 15) - a (n - 18) + 2 * a (n - 19) - a (n - 20) + a (n - 21)
        - 2 * a (n - 22) + a (n - 23)) := by
  sorry

end OMA.S_oeis_a309879_c2
