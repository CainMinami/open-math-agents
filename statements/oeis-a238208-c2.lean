-- corrects: oeis-a238208
import Mathlib

/-!
# A238208: ones in the partitions of n into an odd number of distinct parts, counted

Source: https://oeis.org/A238208
Credit: @pankajarm

The entry. A238208 (offset 0), The total number of 1's in all partitions of n into an odd number
of distinct parts. Data 0, 1, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6, 7, 8, 10, 12, ... In a
partition into distinct parts the part 1 occurs at most once, so a(n) is the number of partitions
of n into an odd number of distinct parts that contain the part 1 (the site's reading).

Earlier edition. The parent oeis-a238208 (its proof is on the upstream default branch) defines
a(n) by a recursion `tails` that counts strictly increasing sequences of parts (word for word
below), not by partitions, and proves that it equals the entry's generating function coefficient
by coefficient. The source clause it leaves out is the count itself: that its `a n` is the number
of partitions named in the entry. The first conjunct below supplies it; the second is the
parent's statement word for word; only the first is new.

What is stated. A partition of `n` is Mathlib's `Nat.Partition n` (a multiset of positive parts
with sum `n`); it has distinct parts when its multiset of parts has no duplicates. `count n` is
the number of partitions of `n` with distinct parts, an odd number of parts, and the part 1.
(1) `count n = a n` for every `n` (both are 0 at `n = 0`). (2) The parent's identity.

Earlier work. No Lean count of these partitions was found on the lanes' branches or in the
upstream files read on 2027-01-01; the proof of (1) is new (removing the part 1, then splitting
on the least allowed part, gives the recursion of `tails`).
-/

namespace OMA.S_oeis_a238208_c2

def tails : ℕ → ℕ → ℕ → ℤ
  | 0, _, total => if total = 0 then 1 else 0
  | r+1, least, total => ∑ j ∈ Finset.range (total+1),
    if least+j ≤ total then tails r (least+j+1) (total-(least+j)) else 0

def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∑ k ∈ Finset.range (n+1), tails (2*k) 2 (n-1)

noncomputable def geometric (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => if w ∣ d then 1 else 0

noncomputable def factors : ℕ → PowerSeries ℤ
  | 0 => 1
  | r+1 => geometric (r+1) * factors r

/-- The number of partitions of `n` into an odd number of distinct parts that contain the part 1. -/
noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {p : Nat.Partition n // p.parts.Nodup ∧ Odd (Multiset.card p.parts) ∧ 1 ∈ p.parts}

theorem main :
    (∀ n : ℕ, (count n : ℤ) = a n) ∧
    (∀ n : ℕ, a n = ∑ k ∈ Finset.range (n+1),
      PowerSeries.coeff n (factors (2*k) * PowerSeries.X^((k+1)*(2*k+1)))) := by
  sorry

end OMA.S_oeis_a238208_c2
