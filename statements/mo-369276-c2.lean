-- corrects: mo-369276
import Mathlib

/-!
# Alfsen–Shultz / Kadison theorem: state space and Jordan structure of C*-algebras

Source: https://mathoverflow.net/questions/369276

For unital C*-algebras `A` and `B`, the state space `States A` (positive unital real-linear
functionals on the self-adjoint part `selfAdjoint A`, equipped with the weak-* topology of
pointwise convergence) is determined by, and completely recovers, the unital Jordan algebra
structure `(selfAdjoint A, 1, x ∘ y = (xy + yx)/2)`:

1. Every unital Jordan isomorphism `e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B` pulls back states
   to an affine weak-* homeomorphism `h : States B ≃ₜ States A`.
2. Conversely (recovering the Jordan structure from the state space), every affine weak-*
   homeomorphism `h : States B ≃ₜ States A` is induced by a unique unital Jordan isomorphism
   `e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B`.
-/

namespace OMA.S_mo_369276_c2

/-- The state space of a unital C*-algebra `A`, modeled as positive unital real-linear
functionals on `selfAdjoint A`. -/
def States (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  { f : selfAdjoint A → ℝ //
    IsLinearMap ℝ f ∧ f 1 = 1 ∧ ∀ x : selfAdjoint A, 0 ≤ (x : A) → 0 ≤ f x }

instance (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    TopologicalSpace (States A) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The Jordan product `x ∘ y = (x * y + y * x) / 2` on the self-adjoint part of a C*-algebra. -/
noncomputable def jordanMul (A : Type) [CStarAlgebra A] (x y : selfAdjoint A) : selfAdjoint A :=
  (2 : ℝ)⁻¹ • ⟨x.val * y.val + y.val * x.val, by
    show star (x.val * y.val + y.val * x.val) = x.val * y.val + y.val * x.val
    rw [star_add, star_mul, star_mul, x.property.star_eq, y.property.star_eq, add_comm]⟩

/-- A map between state spaces is affine if it preserves convex combinations pointwise. -/
def IsAffineStateMap {A B : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (h : States B → States A) : Prop :=
  ∀ (f g fg : States B) (t : ℝ), 0 ≤ t → t ≤ 1 →
    (∀ y : selfAdjoint B, fg.val y = t * f.val y + (1 - t) * g.val y) →
    ∀ x : selfAdjoint A, (h fg).val x = t * (h f).val x + (1 - t) * (h g).val x

/-- A real-linear equivalence `e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B` is a unital Jordan
isomorphism if it preserves `1` and the Jordan product. -/
def IsUnitalJordanIso {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
    (e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B) : Prop :=
  e 1 = 1 ∧ ∀ x y : selfAdjoint A, e (jordanMul A x y) = jordanMul B (e x) (e y)

/-- State spaces of unital C*-algebras depend only on, and uniquely determine, the unital
Jordan algebra structure of their self-adjoint parts: unital Jordan isomorphisms
`selfAdjoint A ≃ₗ[ℝ] selfAdjoint B` correspond canonically and bijectively to affine weak-*
homeomorphisms `States B ≃ₜ States A`. -/
theorem main :
    ∀ (A B : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      (∀ e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B, IsUnitalJordanIso e →
        ∃ h : States B ≃ₜ States A,
          IsAffineStateMap h ∧ ∀ (f : States B) (x : selfAdjoint A), (h f).val x = f.val (e x)) ∧
      (∀ h : States B ≃ₜ States A, IsAffineStateMap h →
        ∃! e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B,
          IsUnitalJordanIso e ∧ ∀ (f : States B) (x : selfAdjoint A), (h f).val x = f.val (e x)) := by
  sorry

end OMA.S_mo_369276_c2
