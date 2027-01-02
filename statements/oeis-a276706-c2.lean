-- corrects: oeis-a276706
import Mathlib

/-!
# A276706: record indices of lcm(n+3, |n-3|)

Source: https://oeis.org/A276706 and https://oeis.org/A249860.
The printed recurrence fails at indices 5, 8 and 9. Following the
review in #157006, start it after degree 9 of the numerator in the
conjectured generating function. The other two claims are unchanged.
Both sequences start at index 1. Records are strict, starting from 0.
-/

namespace OMA.S_oeis_a276706_c2

open PowerSeries

/-- A249860(n) = lcm(n + 3, |n - 3|). -/
def L (n : ℕ) : ℕ := Nat.lcm (n + 3) ((n : ℤ) - 3).natAbs

/-- `n` is the index of a record of A249860. -/
def IsRecord (n : ℕ) : Prop := 1 ≤ n ∧ 0 < L n ∧ ∀ j < n, 1 ≤ j → L j < L n

instance : DecidablePred IsRecord := fun n => by unfold IsRecord; infer_instance

/-- A276706(n): the n-th record index (n >= 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- The conjectured recurrence, closed form and generating function. -/
theorem main :
    (∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3)) ∧
    (∀ n : ℕ, 6 < n → 2 * (a n : ℤ) = 6 * n - 27 - (-1) ^ n) ∧
    mk (fun n => if n = 0 then 0 else (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X)) =
      (X * (1 + X + X ^ 2 - X ^ 4 + X ^ 7 + 3 * X ^ 8) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a276706_c2
