-- corrects: mo-45610
import Mathlib

/-!
Categorical Schur's Lemma, https://mathoverflow.net/questions/45610
Credit: @pankajarm
Partial answer, after John Baez's answer: Schur's lemma for simple objects of a `𝕜`-linear
preadditive category with kernels, `𝕜` algebraically closed and `End X` finite dimensional.
A morphism between simple objects is an isomorphism or zero; every endomorphism of `X` is a
scalar, so `End X` is commutative; `Hom(X, Y)` has dimension at most one, and (when it is finite
dimensional) dimension one exactly when `X ≅ Y`. Schur–Weyl duality and the HOMFLY homology of
torus knots are not covered.
-/

namespace OMA.S_mo_45610_c2

open CategoryTheory CategoryTheory.Limits

theorem main : ∀ (𝕜 C : Type) [Field 𝕜] [IsAlgClosed 𝕜] [Category.{0} C] [Preadditive C]
    [Linear 𝕜 C] [HasKernels C] (X Y : C) [Simple X] [Simple Y] [FiniteDimensional 𝕜 (X ⟶ X)],
    (∀ f : X ⟶ Y, IsIso f ∨ f = 0) ∧
    (∀ f : X ⟶ X, ∃ c : 𝕜, f = c • 𝟙 X) ∧
    (∀ f g : X ⟶ X, f ≫ g = g ≫ f) ∧
    Module.finrank 𝕜 (X ⟶ Y) ≤ 1 ∧
    (FiniteDimensional 𝕜 (X ⟶ Y) → (Module.finrank 𝕜 (X ⟶ Y) = 1 ↔ Nonempty (X ≅ Y))) := by
  sorry

end OMA.S_mo_45610_c2
