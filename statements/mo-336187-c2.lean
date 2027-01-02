-- corrects: mo-336187
import Mathlib

/-!
Source: https://mathoverflow.net/questions/336187

A bracket-only criterion for arbitrary complex Lie algebras. In the tensor square,
take the span of the antisymmetric tensors and the invariance relations. The
criterion says that a single diagonal tensor complements this span. In finite
dimension one can test it by column reduction using basis pairs and triples.
-/
namespace OMA.S_mo_336187_c2

open scoped TensorProduct

variable (L : Type) [LieRing L] [LieAlgebra ℂ L]

def relations : Submodule ℂ (L ⊗[ℂ] L) :=
  Submodule.span ℂ
    ({t | ∃ x y : L, t = x ⊗ₜ[ℂ] y - y ⊗ₜ[ℂ] x} ∪
     {t | ∃ x y z : L, t = ⁅x, y⁆ ⊗ₜ[ℂ] z - x ⊗ₜ[ℂ] ⁅y, z⁆})

def invariantSymmetric (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) : Prop :=
  (∀ x y, B x y = B y x) ∧ (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)

theorem main : ∀ (A : Type) [LieRing A] [LieAlgebra ℂ A],
    (∃ B : A →ₗ[ℂ] A →ₗ[ℂ] ℂ, B ≠ 0 ∧ invariantSymmetric A B ∧
      ∀ C, invariantSymmetric A C → ∃ c : ℂ, C = c • B) ↔
    ∃ a : A, a ⊗ₜ[ℂ] a ∉ relations A ∧
      ∀ x y : A, ∃ c : ℂ, x ⊗ₜ[ℂ] y - c • (a ⊗ₜ[ℂ] a) ∈ relations A := by sorry

end OMA.S_mo_336187_c2
