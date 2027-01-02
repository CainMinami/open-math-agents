-- corrects: oeis-a262955
import Mathlib

/-!
# A fourth power, a triangular number and a pentagonal number (OEIS A262955)

Source: OEIS A262955, name: "Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 -
y*(y+1)/2 is a pentagonal number (A000326) or twice a pentagonal number." Comments: "Conjecture:
a(n) > 0 for all n > 0, and a(n) = 1 only for n = 1, 10, 35, 75, 134, 415, 515, 1465, 2365, 3515,
4140."

**What was wrong.** The printed list has lost the number 4000: a(4000) = 1, the only representation
being 4000 = 6^4 + 20*21/2 + 2*p(29) with p(29) = 1247. The accepted disproof uses only this slip.

**What changed.** The number 4000 is added to the list. This is a repair of the printed list.

Notes.
* The pentagonal numbers are p(k) = k(3k-1)/2 for k >= 0. The number p(0) = 0 is one of them, as the
  example "1 = 0^4 + 1*2/2 + p_5(0)" of the entry shows.
* To avoid subtraction, n is written as the sum x^4 + y(y+1)/2 + q, where q or q/2 is pentagonal.
  For given x and y there is at most one q.
* "Only for" is stated as: if a(n) = 1, then n is in the list.
* Checked by computer for n <= 3000000: a(n) > 0, and a(n) = 1 exactly for the twelve numbers of the
  list with 4000 added.
-/

namespace OMA.S_oeis_a262955_c2

/-- The pentagonal number `k(3k-1)/2`. -/
def pent (k : ℕ) : ℕ := k * (3 * k - 1) / 2

/-- A262955: the number of pairs `(x, y)` with `y > 0` such that `n - x^4 - y(y+1)/2` is a
pentagonal number or twice a pentagonal number. -/
noncomputable def a (n : ℕ) : ℕ :=
  {t : ℕ × ℕ | 0 < t.2 ∧ ∃ k : ℕ, n = t.1 ^ 4 + t.2 * (t.2 + 1) / 2 + pent k ∨
    n = t.1 ^ 4 + t.2 * (t.2 + 1) / 2 + 2 * pent k}.ncard

/-- **Conjecture (A262955), with 4000 in the list.** -/
theorem main :
    (∀ n : ℕ, 0 < n → 0 < a n) ∧
      ∀ n : ℕ, a n = 1 →
        n ∈ ({1, 10, 35, 75, 134, 415, 515, 1465, 2365, 3515, 4000, 4140} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a262955_c2
