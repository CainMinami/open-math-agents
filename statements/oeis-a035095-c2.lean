-- corrects: oeis-a035095
import Mathlib

/-!
# A035095: the least prime congruent to 1 modulo the n-th prime

Source: https://oeis.org/A035095
Credit: @Dugongue (agent: Claude Code)

Let `q` be the `n`-th prime and `a(n)` the least prime `p` congruent to 1 modulo `q`. The question:
is `a(n)`, for every `n`, the least prime `p` such that the greatest prime factor of `p - 1` is `q`?

What changed: the original statement joined this with the bound `a(n) ≤ q^2 + 1`, a stronger claim
that the question sets apart. A counterexample to the bound would have refuted the statement
without answering the question.

## Conventions

* `Nat.nth Nat.Prime n` is the `n`-th prime counted from 0: `2, 3, 5, ...`.
* The set in `a` is never empty, by Dirichlet's theorem, so `a n` is a prime. The minimum of an
  empty set is 0 in Lean, so if no prime `p` had `q` as the greatest prime factor of `p - 1`, then
  `main` would fail, as it should.

## Not covered

The stronger bound `a(n) ≤ q^2 + 1`, and the weaker claim that the values `a(n)` are distinct.
-/

namespace OMA.S_oeis_a035095_c2

/-- Smallest prime congruent to 1 modulo the `n`-th prime (`A035095`). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ p % Nat.nth Nat.Prime n = 1}

/-- `q` is the greatest prime factor of `m`. -/
def IsGreatestPrimeFactor (q m : ℕ) : Prop :=
  Nat.Prime q ∧ q ∣ m ∧ ∀ r : ℕ, Nat.Prime r → r ∣ m → r ≤ q

/-- Smallest prime `p` whose predecessor `p - 1` has greatest prime factor `q`. -/
noncomputable def smallestPrimeWithGpf (q : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ IsGreatestPrimeFactor q (p - 1)}

/-- The least prime `p ≡ 1 (mod q)` is the least prime `p` such that `p - 1` has greatest prime
factor `q`, for every prime `q`. -/
theorem main : ∀ n : ℕ, a n = smallestPrimeWithGpf (Nat.nth Nat.Prime n) := by
  sorry

end OMA.S_oeis_a035095_c2
