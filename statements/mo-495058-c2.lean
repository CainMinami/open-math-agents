-- corrects: mo-495058
import Mathlib

/-!
Bounds on the largest singular value computable in O(n^2), https://mathoverflow.net/questions/495058
Credit: @pankajarm
This is a partial answer, mainly for the class of entrywise nonnegative matrices (the post also asks about
restricted classes). `‖A‖` is the spectral norm and `Aᵀ (A x)` costs two matrix-vector products. `main` proves:
(1) for any real `A` and any positive vector `x`, if `|A|ᵀ (|A| x) ≤ u x` entrywise then `‖A‖² ≤ u` (Schur test);
(2) for any real `A` and any positive `x`, if `l x ≤ Aᵀ (A x)` entrywise then `l ≤ ‖A‖²`;
(3) for nonnegative `A`, `‖A‖ < 1` if and only if some positive vector `x` has `Aᵀ (A x) < x` in every entry.
So for nonnegative matrices `‖A‖ < 1` always has a certificate that is checked with two matrix-vector products.
Operation counts are only described, not formalized. How fast `x` can be found, and whether `‖A‖ ≤ 1` can be
decided in O(n^2) steps for general `A`, stay open here.
-/

namespace OMA.S_mo_495058_c2

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The entrywise absolute value of a matrix. -/
def absM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := fun i j => |A i j|

theorem main :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (u : ℝ), 0 ≤ u → (∀ j, 0 < x j) →
      (∀ j, ((absM A)ᵀ *ᵥ (absM A *ᵥ x)) j ≤ u * x j) → ‖A‖ ^ 2 ≤ u) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (l : ℝ), 0 < n → (∀ j, 0 < x j) →
      (∀ j, l * x j ≤ (Aᵀ *ᵥ (A *ᵥ x)) j) → l ≤ ‖A‖ ^ 2) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), (∀ i j, 0 ≤ A i j) →
      (‖A‖ < 1 ↔ ∃ x : Fin n → ℝ, (∀ j, 0 < x j) ∧ ∀ j, (Aᵀ *ᵥ (A *ᵥ x)) j < x j)) := by sorry

end OMA.S_mo_495058_c2
