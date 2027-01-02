-- corrects: oeis-a111883
import Mathlib

/-!
# A111883: Squared involution counts and Mathar's order-3 recurrence

Source: https://oeis.org/A111883 and https://oeis.org/A000085
Credit: @Heart-galaxy (parent statement oeis-a111883), @yhay81 (corrected edition).

The parent statement `oeis-a111883` defined `involutions n` (A000085) directly by the
recurrence `t(n + 2) = t(n + 1) + (n + 1) * t(n)`, reducing R. J. Mathar's order-3 recurrence
for `a(n) = A000085(n)^2` (Oct 05 2014) to a 7-line `simp; ring` identity.

This corrected edition defines `involutions n` directly from the combinatorial definition of
A000085 as the number of self-inverse permutations `σ : Equiv.Perm (Fin n)` with `σ * σ = 1`,
defines `a n = (involutions n : ℤ) ^ 2`, and states Mathar's order-3 recurrence for all `n ≥ 3`:
`a n - n * a (n - 1) - n * (n - 1) * a (n - 2) + (n - 1) * (n - 2) ^ 2 * a (n - 3) = 0`.

Not covered: exponential generating function and Munarini's (2017) matrix/analytic derivations.
-/

namespace OMA.S_oeis_a111883_c2

/-- A000085(n): the number of involutions (`σ * σ = 1`) in `Equiv.Perm (Fin n)`. -/
def involutions (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ * σ = 1)).card

/-- A111883(n) = A000085(n)^2. -/
def a (n : ℕ) : ℤ := (involutions n : ℤ) ^ 2

/-- Mathar's order-3 recurrence for A111883 (`n ≥ 3`). -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    a n - (n : ℤ) * a (n - 1) - (n : ℤ) * ((n : ℤ) - 1) * a (n - 2) +
      ((n : ℤ) - 1) * ((n : ℤ) - 2) ^ 2 * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a111883_c2
