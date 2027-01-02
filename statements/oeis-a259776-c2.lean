-- corrects: oeis-a259776
import Mathlib

/-!
# The order of the recurrence for derangements with bounded displacement (OEIS A259776)

Source: OEIS A259776, comments, Jul 07 2015: "Conjecture: Column k > 0 has a linear recurrence (with
constant coefficients) of order = A005317(k) = (2^k + C(2*k,k))/2." Name of the entry: "Number
A(n,k) of permutations p of [n] with no fixed points and displacement of elements restricted by k: 1
<= |p(i)-i| <= k".

**What was wrong.** The earlier file only asked for some recurrence of this order with nonzero last
coefficient. That is the upper bound, and it is known. The equality sign in the source says that
this is the order of the column, that is, the least possible one.

**What changed.** `main` has both halves: the recurrence of order (2^k + C(2k,k))/2 holds from the
first term on, and no recurrence of smaller order holds, not even from some later term on.

Notes.
* A recurrence of order r has rational coefficients here. Order 0 would say that the column is zero
  from some point on.
* The first half is the easy one: transposing the permutation matrix pairs the states of the
  transfer matrix. The second half is open for general k.
* Known: a manuscript of Nov 28 2026 linked in the entry proves the case k = 7, and by computation k
  = 8 and k = 9. It does not treat all k.
* Checked by computer (Berlekamp-Massey modulo 2^61 - 1): the order is 2, 5, 14, 43, 142, 494 for k
  = 1, ..., 6, as predicted.
-/

namespace OMA.S_oeis_a259776_c2

/-- `A n k`: the number of permutations `p` of `n` points with `1 ≤ |p(i) - i| ≤ k` for all `i`. -/
def A (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
    ∀ i : Fin n, 1 ≤ ((p i : ℤ) - (i : ℤ)).natAbs ∧ ((p i : ℤ) - (i : ℤ)).natAbs ≤ k).card

/-- From the index `N` on, column `k` satisfies a linear recurrence of order `r` with constant
rational coefficients. -/
def HasRecurrence (k r N : ℕ) : Prop :=
  ∃ c : Fin r → ℚ, ∀ n : ℕ, N ≤ n → (A (n + r) k : ℚ) = ∑ j : Fin r, c j * (A (n + j) k : ℚ)

/-- **Conjecture (A259776).** For `k > 0` the order of the linear recurrence of column `k` is
`(2^k + C(2k,k))/2`. -/
theorem main :
    ∀ k : ℕ, 0 < k →
      HasRecurrence k ((2 ^ k + (2 * k).choose k) / 2) 0 ∧
        ∀ r N : ℕ, HasRecurrence k r N → (2 ^ k + (2 * k).choose k) / 2 ≤ r := by
  sorry

end OMA.S_oeis_a259776_c2
