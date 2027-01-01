-- corrects: mo-284104
import Mathlib

namespace OMA.S_mo_284104_c2

/-- Finite presentation by noncommutative generators and two-sided relations. -/
def Presented (A : Type) [Ring A] [Algebra ℂ A] : Prop :=
  ∃ (n : ℕ) (f : FreeAlgebra ℂ (Fin n) →ₐ[ℂ] A) (r : Set (FreeAlgebra ℂ (Fin n))),
    Function.Surjective f ∧ r.Finite ∧ TwoSidedIdeal.ker f = TwoSidedIdeal.span r

/-- MO 284104. Exactly the pairs admitting a linear projection onto B
that reduces every C-word to a linear combination of common words work.
The generating sets themselves need not be finite. -/
theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℂ A] [Nontrivial A] [NoZeroDivisors A]
      [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ], Presented A →
    ∀ (B C : Subalgebra ℂ A), B.FG → C.FG →
    ∀ (s t : Set A), Algebra.adjoin ℂ s = B → Algebra.adjoin ℂ t = C →
      (B ⊓ C = Algebra.adjoin ℂ (s ∩ t) ↔
        ∃ P : A →ₗ[ℂ] A, (∀ x, P x ∈ B) ∧
          (∀ x ∈ Submonoid.closure s, P x = x) ∧
          ∀ y ∈ Submonoid.closure t,
            P y ∈ Submodule.span ℂ (Submonoid.closure (s ∩ t) : Set A)) := by sorry

end OMA.S_mo_284104_c2
