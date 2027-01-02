-- corrects: mo-53109
import Mathlib

/-!
Something new in old question about sums of three polynomial cubes ?, https://mathoverflow.net/questions/53109
Credit: @pankajarm
Partial answer. Proved: `X` is a sum of four cubes in `ℚ[X]` (the question's identity (a)), but `X` is not a sum of
any finite number of cubes in `ℤ[X]` (in particular not of three), by the derivative argument in Watson's comment:
differentiating gives `1 = 3 * (...)`, impossible mod 3. Whether `X` is a sum of three cubes in `ℚ[X]` is not covered.
-/

namespace OMA.S_mo_53109_c2

open Polynomial

theorem main :
    (∃ a : Fin 4 → ℚ[X], (X : ℚ[X]) = ∑ i, a i ^ 3) ∧
    (∀ (m : ℕ) (a : Fin m → ℤ[X]), (X : ℤ[X]) ≠ ∑ i, a i ^ 3) := by
  sorry

end OMA.S_mo_53109_c2
