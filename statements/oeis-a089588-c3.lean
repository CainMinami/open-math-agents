-- corrects: oeis-a089588-c2
import Mathlib

/-!
# OEIS A089588: Values of A089587 at 2^n + 1

Source: https://oeis.org/A089588

For n > 2, A089587(n) is the smallest integer k with 0 < k < n that maximizes the number of
integers m in {1, ..., n - 1} satisfying (k^m mod n) > (k^(m+1) mod n), with A089587(1) = 0
and A089587(2) = 1. The sequence A089588 is defined by a(n) = A089587(2^n + 1) for n >= 0.

The conjecture states that a(n) = 2 if and only if n is a power of 2, equivalently that among
numbers of the form 2^n + 1, A089587 takes the value 2 precisely at the Fermat numbers
2^(2^k) + 1.

What was missing in `oeis-a089588-c2`: `oeis-a089588-c2` stated only the necessary condition
(the `only if` direction) and changed the domain from numbers of the form 2^n + 1 to all
positive integers n, omitting the converse direction that every Fermat number gives 2.
`oeis-a089588-c3` restores the full biconditional on the sequence a(n) = A089587(2^n + 1)
for all natural numbers n.
-/

namespace OMA.S_oeis_a089588_c3

/-- Number of m in {1, ..., n - 1} such that (k^(m + 1) mod n) < (k^m mod n). -/
def descCount (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1)).filter (fun m => k ^ (m + 1) % n < k ^ m % n)).card

/-- A089587(n): 0 for n = 1, 1 for n = 2, and for n > 2 the smallest k with 0 < k < n
maximizing `descCount n k`. -/
noncomputable def A089587 (n : ℕ) : ℕ :=
  if n = 1 then 0 else if n = 2 then 1 else
    sInf {k : ℕ | 0 < k ∧ k < n ∧ ∀ j : ℕ, 0 < j → j < n → descCount n j ≤ descCount n k}

/-- A089588(n) = A089587(2^n + 1) for n >= 0. -/
noncomputable def a (n : ℕ) : ℕ := A089587 (2 ^ n + 1)

/-- Conjecture: a(n) = 2 if and only if n is a power of 2. -/
theorem main : ∀ n : ℕ, a n = 2 ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OMA.S_oeis_a089588_c3
