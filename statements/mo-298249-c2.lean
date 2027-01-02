-- corrects: mo-298249
import Mathlib

/-!
Generalized viscosity sub(super)solution and its convolution, https://mathoverflow.net/questions/298249
Credit: @pankajarm
Background result on the cones of the question, in ℝⁿ = `Fin n → ℝ`, n ≥ 1. If Γ is an open convex cone,
Γ ≠ ℝⁿ, invariant under permuting coordinates and containing the positive orthant, then every x ∈ Γ has
x₁ + ... + xₙ > 0 and every x in the closure of Γ has sum ≥ 0. The half-space {sum > 0} is itself such a cone,
so it is the largest one. The question (whether the mollification [u]_r of a viscosity Γ-solution is again a
viscosity Γ-subsolution) is not covered.
-/

namespace OMA.S_mo_298249_c2

/-- The conditions the question puts on `Γ`. -/
def Admissible (n : ℕ) (Γ : ConvexCone ℝ (Fin n → ℝ)) : Prop :=
  IsOpen (Γ : Set (Fin n → ℝ)) ∧ (Γ : Set (Fin n → ℝ)) ≠ Set.univ ∧
  (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), x ∈ Γ → x ∘ σ ∈ Γ) ∧
  (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → x ∈ Γ)

theorem main :
    ∀ n : ℕ, 0 < n →
      (∀ Γ : ConvexCone ℝ (Fin n → ℝ), Admissible n Γ →
        (∀ x ∈ Γ, 0 < ∑ i, x i) ∧ ∀ x ∈ closure (Γ : Set (Fin n → ℝ)), 0 ≤ ∑ i, x i) ∧
      ∃ H : ConvexCone ℝ (Fin n → ℝ), Admissible n H ∧ ∀ x, x ∈ H ↔ 0 < ∑ i, x i := by sorry

end OMA.S_mo_298249_c2
