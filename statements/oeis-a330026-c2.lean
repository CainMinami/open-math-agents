-- corrects: oeis-a330026
import Mathlib

/-!
# A bound for the next prime from Gilbreath triangles (OEIS A330026)

Source: OEIS A330026, name: "a(n) is the number of integers k > prime(n) such that all rows (after
the initial row) of the triangle of absolute differences of the (n+1)-tuple (prime(1), ...,
prime(n), k) all start with 1." Comments: "Conjecture: Prime(n+1) is always between prime(n)+2 and
prime(n)+2*a(n)."

**What was wrong.** The earlier file started at n = 1. There prime(2) = 3 is smaller than prime(1) +
2 = 4, so the claim fails for a trivial reason: 2 and 3 are the only primes at distance 1. The
accepted disproof uses only this case.

**What changed.** The range is n >= 2. This is a repair of the printed sentence, which gives no
range.

Notes.
* Between includes the two ends. This is needed: prime(3) = 5 = prime(2) + 2 = prime(2) + 2*a(2),
  because a(2) = 1.
* For n >= 2 the lower bound is clear. The content is the upper bound.
* The set of these k is finite, since k - prime(n) is at most 1 plus the sum of the last entries of
  the rows after the initial one.
* `main` implies Gilbreath's conjecture (`statements/oeis-a036262.lean`): a(n) > 0 for every n >= 2
  says that the rows of (prime(1), ..., prime(n)) start with 1. So it is at least as hard.
* Checked by computer for 2 <= n < 1200: the claim holds, and the first values of a(n) agree with
  the entry (1, 1, 2, 2, 5, 4, 5, 4, 5, 6, 10, ...).
-/

namespace OMA.S_oeis_a330026_c2

/-- The `n`-th prime, counted from `1`: `pr 1 = 2`. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The list of absolute differences of neighbouring entries. -/
def diffRow (l : List ℤ) : List ℤ := List.zipWith (fun x y => |y - x|) l l.tail

/-- The rows `1, ..., n` of the triangle of absolute differences of `(pr 1, ..., pr n, k)` all
start with `1`. The initial row is row `0`. -/
def Good (n k : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ n →
    (diffRow^[i] ((List.range n).map (fun j => (pr (j + 1) : ℤ)) ++ [(k : ℤ)])).head? = some 1

/-- A330026. -/
noncomputable def a (n : ℕ) : ℕ := {k : ℕ | pr n < k ∧ Good n k}.ncard

/-- **Conjecture (A330026), for `n ≥ 2`.** The next prime after `pr n` lies between `pr n + 2` and
`pr n + 2 * a(n)`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → pr n + 2 ≤ pr (n + 1) ∧ pr (n + 1) ≤ pr n + 2 * a n := by
  sorry

end OMA.S_oeis_a330026_c2
