-- corrects: oeis-a251716
import Mathlib

/-!
# A251716, the positions of the entries of A251637 in A098550

https://oeis.org/A251716
https://oeis.org/A251637
https://oeis.org/A098550

The conjecture is read as a statement about occurrences in the whole
antidiagonal listing of A251716. Its rows are indexed by *all* primes
dividing a term, so a position can belong to several rows. For example
the published table has T(2,3) = T(3,1) = 7, since a(7) = 15.
-/

namespace OMA.S_oeis_a251716_c2

/-- Yellowstone, indexed from 1. The auxiliary a(0) = 0 merely excludes
zero from the list of unused numbers. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : 3 < n then
    sInf {x : ℕ | 0 < x ∧ (∀ i : ℕ, i < n → a i ≠ x) ∧
      Nat.Coprime x (a (n - 1)) ∧ ¬ Nat.Coprime x (a (n - 2))}
  else n
termination_by n
decreasing_by all_goals omega

/-- Row n of A251716 enumerates the indices of the multiples of the
n-th prime in order of appearance. Both n and k start at 1. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.nth (fun i => 1 ≤ i ∧ Nat.nth Nat.Prime (n - 1) ∣ a i) (k - 1)

/-- In the antidiagonal starting at (d,1) there are d entries.
The first cells are (1,1), (2,1), (1,2), (3,1), (2,2), (1,3). -/
def occursAt (m j : ℕ) : Prop :=
  ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ j = (n + k - 2) * (n + k - 1) / 2 + k ∧ T n k = m

theorem main :
    (∀ m : ℕ, 1 ≤ m → ∃! i : ℕ, 1 ≤ i ∧ a i = m) ↔
    (∀ m : ℕ, 1 < m → ∃! j : ℕ, 1 ≤ j ∧ occursAt m j) := by sorry

end OMA.S_oeis_a251716_c2
