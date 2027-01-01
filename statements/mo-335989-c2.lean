-- corrects: mo-335989
import Mathlib

/-!
Source https://mathoverflow.net/questions/335989

The L nonempty blocks partition K columns (up to column permutation).
At stage n enumerate all vectors of positive fractions with numerators and
denominators at most n+1. Any grid minimizer eventually achieves arbitrary
additive accuracy against all strictly positive real competitors at once.
This does not require attainment on the open orthant.
-/
namespace OMA.S_mo_335989_c2

noncomputable def cost {L K : ℕ} (blocks : Fin L → Finset (Fin K))
    (B : Matrix (Fin L) (Fin K) ℝ) (c : Fin L → ℝ) (α : ℝ) (x : Fin K → ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin L => ∑ j ∈ blocks i, x j ≠ 0)).card : ℝ) +
    α * ∑ i, ((∑ j, B i j * x j) - c i)^2

noncomputable def grid (K n : ℕ) : Finset (Fin K → ℝ) := by
  classical
  exact Finset.univ.image (fun p : Fin K → Fin (n+1) × Fin (n+1) =>
    fun j => (((p j).1.val : ℝ) + 1) / (((p j).2.val : ℝ) + 1))

theorem main : ∀ (L K : ℕ), L < K →
    ∀ (blocks : Fin L → Finset (Fin K)), (∀ i, (blocks i).Nonempty) →
    (∀ j, ∃! i, j ∈ blocks i) →
    ∀ (B : Matrix (Fin L) (Fin K) ℝ) (c : Fin L → ℝ) (α : ℝ), 0 ≤ α →
    let f := cost blocks B c α
    (∀ n, ∃ x ∈ grid K n, ∀ y ∈ grid K n, f x ≤ f y) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ grid K n,
      (∀ y ∈ grid K n, f x ≤ f y) →
      (∀ j, 0 < x j) ∧ ∀ z, (∀ j, 0 < z j) → f x < f z + ε := by
  sorry

end OMA.S_mo_335989_c2
