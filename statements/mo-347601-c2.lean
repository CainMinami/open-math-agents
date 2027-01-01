-- corrects: mo-347601
import Mathlib

/-!
MathOverflow 347601. The displayed polynomial has n copies of the full product,
so the secular equation away from the poles has right hand side n x.
The symmetric eigenvalue formula gives every root with multiplicity, including
roots at repeated diagonal entries.
-/
namespace OMA.S_mo_347601_c2

open Matrix Finset

noncomputable def model {n : ℕ} (α β : Fin n → ℝ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let u := fun i => Real.sqrt (α i / (n * x))
  diagonal β - vecMulVec u u

theorem main : ∀ (n : ℕ), 0 < n → ∀ (α β : Fin n → ℝ) (x : ℝ),
    (∀ i, 0 < α i) → (∀ i, 0 < β i) → 0 < x →
    ∃ h : (model α β x).IsHermitian, ∀ t : ℝ,
      (∑ i, (β i - α i / x - t) * ∏ j ∈ univ.erase i, (β j - t)) =
        n * ∏ i, (h.eigenvalues i - t) := by sorry

end OMA.S_mo_347601_c2
