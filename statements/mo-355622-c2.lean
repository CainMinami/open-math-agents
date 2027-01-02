-- corrects: mo-355622
import Mathlib

/-!
Juan, MathOverflow 355622. We use real matrices in linear map form.
The entries of H are indexed by block, local row and column. Lebesgue
almost everywhere includes the iid standard Gaussian model. Each W i
is a full row rank block, and stacking the compositions gives WH.
The minimum is k minus the largest dimension of a common input
subspace on which block i has rank at most l - m i.
-/
namespace OMA.S_mo_355622_c2

open MeasureTheory Module

abbrev V (d : ℕ) := Fin d → ℝ
abbrev DataH (n l k : ℕ) := Fin n → Fin l → Fin k → ℝ

noncomputable def block {n l k : ℕ} (H : DataH n l k) (i : Fin n) : V k →ₗ[ℝ] V l :=
  Matrix.mulVecLin (Matrix.of (H i))

abbrev Blocks {n : ℕ} (l : ℕ) (m : Fin n → ℕ) := ∀ i, V l →ₗ[ℝ] V (m i)

noncomputable def ranks {n l k : ℕ} (H : DataH n l k) (m : Fin n → ℕ) : Set ℕ :=
  {r | ∃ W : Blocks l m, (∀ i, Function.Surjective (W i)) ∧
    finrank ℝ (LinearMap.range (LinearMap.pi fun i => (W i).comp (block H i))) = r}

theorem main : ∀ (n l k : ℕ), 0 < n → 0 < l → 0 < k →
    ∀ m : Fin n → ℕ, (∀ i, 1 ≤ m i ∧ m i ≤ l) →
    ∀ᵐ H : DataH n l k ∂volume,
      finrank ℝ (LinearMap.range (LinearMap.pi (block H))) = min (n * l) k →
      ∃ d : ℕ, IsGreatest
        {a | ∃ T : Submodule ℝ (V k), finrank ℝ T = a ∧
          ∀ i, finrank ℝ (T.map (block H i)) ≤ l - m i} d ∧
        IsLeast (ranks H m) (k - d) ∧
        ((∀ i, m i = 1) → (k : ℝ)^2 ≤ (n : ℝ) * ((k : ℝ) - l) →
          ((k - d : ℕ) : ℝ) ≤ (n : ℝ) * ((k : ℝ) - l) / k) := by sorry

end OMA.S_mo_355622_c2
