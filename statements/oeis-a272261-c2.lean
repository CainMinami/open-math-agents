-- corrects: oeis-a272261
import Mathlib

/-!
# A272261: one-to-one functions [n] → [2n] avoiding x and 2n+1-x, Mathar's recurrence

Source: https://oeis.org/A272261
Entry (offset 0): Number of one-to-one functions f from [n] to [2n] where f(x) may not be equal to x
or to 2n+1-x.
Data: 1, 0, 4, 40, 576, 10528, 233920, 6124032, ...
Conjecture (R. J. Mathar, Jan 27 2020): D-finite with recurrence
a(n) + 2*(-2*n+1)*a(n-1) - 4*a(n-2) = 0.

Correction. The earlier edition `oeis-a272261` takes the exponential generating function recorded in
the entry as the definition of a(n), so it says nothing about functions. Here a(n) is the count that
the entry names, and Mathar's recurrence is stated for the count itself.

Encoding. [n] = {1, ..., n} and [2n] = {1, ..., 2n} are `Fin n` and `Fin (2 * n)`, where the element
i of `Fin` stands for the number i + 1. So f(x) ≠ x and f(x) ≠ 2n+1-x are written with the numbers
`(x : ℕ) + 1` and `(f x : ℕ) + 1`. The subtraction is exact because x + 1 ≤ n.
The recurrence involves a(n-2), so it is stated for n ≥ 2.
Checked by a separate enumeration for n ≤ 4.
-/

namespace OMA.S_oeis_a272261_c2

/-- A272261(n): the number of one-to-one functions f from [n] to [2n] with f(x) ≠ x and
f(x) ≠ 2n+1-x for every x. -/
noncomputable def a (n : ℕ) : ℕ :=
  {f : Fin n → Fin (2 * n) | Function.Injective f ∧
    ∀ x, (f x : ℕ) + 1 ≠ (x : ℕ) + 1 ∧ (f x : ℕ) + 1 ≠ 2 * n + 1 - ((x : ℕ) + 1)}.ncard

/-- Mathar's conjectured recurrence for A272261. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (a n : ℤ) + 2 * (-2 * (n : ℤ) + 1) * a (n - 1) - 4 * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a272261_c2
