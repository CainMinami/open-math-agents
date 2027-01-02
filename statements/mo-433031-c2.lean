-- corrects: mo-433031
import Mathlib

/-!
Smallest number whose residues are all different when divided by the first n primes,
https://mathoverflow.net/questions/433031
Credit: @pankajarm
`a` is the least `b > 0` with pairwise distinct residues at the first `n ≥ 1` primes (A279073)
and `a'` the same for the first `n + 1` primes; `pr i` is the `i`-th prime with `pr 0 = 2`.
`main` describes when the sequence stays constant (as in the plateau `A 8 = ⋯ = A 13 = 129`):
`a ≤ a'`; `a' = a` iff the residue of `a` at the new prime `pr n` differs from its other residues;
`a' = a` forces `pr (n-1) ≤ a`; and `pr (n-1) ≤ a < pr n` gives `a' = a`.
Partial answer: this is the step-to-step mechanism only; the asymptotic size of `A n` is not covered.
-/

namespace OMA.S_mo_433031_c2

/-- The `i`-th prime, counting from `i = 0`. -/
noncomputable def pr (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- `b` has pairwise distinct residues modulo the first `n` primes. -/
def DistinctResidues (n b : ℕ) : Prop :=
  ∀ i < n, ∀ j < n, b % pr i = b % pr j → i = j

theorem main : ∀ n a a' : ℕ, 0 < n →
    IsLeast {b : ℕ | 0 < b ∧ DistinctResidues n b} a →
    IsLeast {b : ℕ | 0 < b ∧ DistinctResidues (n + 1) b} a' →
    a ≤ a' ∧
    (a' = a ↔ ∀ i < n, a % pr n ≠ a % pr i) ∧
    (a' = a → pr (n - 1) ≤ a) ∧
    (pr (n - 1) ≤ a → a < pr n → a' = a) := by sorry

end OMA.S_mo_433031_c2
