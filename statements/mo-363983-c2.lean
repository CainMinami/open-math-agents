-- corrects: mo-363983
import Mathlib

/-!
MathOverflow 363983, Rajesh Dachiraju. The minimum runs over distinct indices.
For a positive definite real symmetric matrix, bounding every ordered pair
of eigenvalue magnitudes by the same factor is equivalent to bounding
the largest magnitude divided by the smallest.
-/
namespace OMA.S_mo_363983_c2
open Matrix
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
noncomputable def gram {m n : ℕ} (f : E m → ℝ) (x : Fin n → E m) :=
  Matrix.of fun i j => f (x i - x j)

theorem main :
    ∀ (m : ℕ), 0 < m → ∀ f : E m → ℝ, (∀ z, 0 < f z) →
    (∀ z, f (-z) = f z) → (∀ (n : ℕ) (x : Fin n → E m), (gram f x).PosSemidef) →
    ∀ α ε : ℝ, 0 < α → 0 < ε → ∃ K : ℝ, ∀ (n : ℕ) (x : Fin n → E m),
    (∀ i j, i ≠ j → ε ≤ ‖x i - x j‖) →
    (∃ i j, i ≠ j ∧ ‖x i - x j‖ = ε) →
    let A := gram f x + α • (1 : Matrix (Fin n) (Fin n) ℝ)
    ∀ a b : ℝ, (∃ u ≠ (0 : Fin n → ℝ), A *ᵥ u = a • u) →
      (∃ v ≠ (0 : Fin n → ℝ), A *ᵥ v = b • v) → |a| ≤ K * |b| := by sorry
end OMA.S_mo_363983_c2
