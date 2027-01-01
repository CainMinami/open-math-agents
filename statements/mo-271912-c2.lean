-- corrects: mo-271912
import Mathlib

/-!
# Restricted block similarity and invariant subspaces

Source: https://mathoverflow.net/questions/271912

We represent matrices by their linear operators. The left side evaluates
the conjugation by diag(I,T) on arbitrary inputs (x,y). The criterion
on the right uses only the original operator and the coordinate projections.
-/

namespace OMA.S_mo_271912_c2

theorem main : ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (A B C D : X →ₗ[ℝ] X),
    (∃ (T : X ≃ₗ[ℝ] X) (E F G : X →ₗ[ℝ] X), ∀ x y : X,
      (A x + B (T.symm y), T (C x + D (T.symm y))) =
      (E x + F y, G x + (E + F - G) y)) ↔
    ∃ W : Submodule ℝ (X × X),
      (∀ x y : X, (x, y) ∈ W → (A x + B y, C x + D y) ∈ W) ∧
      Function.Bijective (fun w : W => w.val.1) ∧
      Function.Bijective (fun w : W => w.val.2) := by sorry

end OMA.S_mo_271912_c2
