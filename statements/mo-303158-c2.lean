-- corrects: mo-303158
import Mathlib

/-!
Does the first Tachikawa conjecture imply the Nakayama conjecture?, https://mathoverflow.net/questions/303158
Credit: @pankajarm
Partial answer: a description of the Nakayama condition Ext^j(A/AfA, A) ≠ 0 in degrees j = 0 and j = 1, for right modules
as in the question. Let A be any ring and f an idempotent such that the left module Af is faithful. `main` proves:
Hom(A/AfA, A) = 0; and Ext^1(A/AfA, A) ≠ 0 exactly when some additive endomorphism of Af that commutes with right
multiplication by fAf is not left multiplication by an element of A. So the implication asked for holds, with j = 1,
whenever A → End_{fAf}(Af) is not surjective. The case where this map is surjective is left open, and the groups
Ext^i(D(A), A) do not occur in `main`.
-/

namespace OMA.S_mo_303158_c2

open CategoryTheory CategoryTheory.Abelian MulOpposite

/-- The ideal `AfA` as a right `A`-submodule of `A` (right modules are modules over `Aᵐᵒᵖ`). -/
def AfA {A : Type} [Ring A] (f : A) : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {z | ∃ x y : A, z = x * f * y}

/-- The additive group `Af = {a f : a ∈ A}`. -/
def Af {A : Type} [Ring A] (f : A) : AddSubgroup A := (AddMonoidHom.mulRight f).range

/-- `A → End_{fAf}(Af)` is surjective: every additive `φ : Af → Af` with `φ (x (f c f)) = φ x (f c f)` is the left
multiplication by some `a ∈ A`. -/
def DoubleCentralizer {A : Type} [Ring A] (f : A) : Prop :=
  ∀ φ : Af f →+ Af f,
    (∀ (x y : Af f) (c : A), (y : A) = x * (f * c * f) → (φ y : A) = φ x * (f * c * f)) →
      ∃ a : A, ∀ x : Af f, (φ x : A) = a * x

theorem main : ∀ (A : Type) [Ring A] (f : A), f * f = f → (∀ a : A, (∀ x ∈ Af f, a * x = 0) → a = 0) →
    letI : HasExt.{0} (ModuleCat.{0} Aᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Aᵐᵒᵖ)
    (∀ g : (A ⧸ AfA f) →ₗ[Aᵐᵒᵖ] A, g = 0) ∧
    (Nontrivial (Ext.{0} (ModuleCat.of Aᵐᵒᵖ (A ⧸ AfA f)) (ModuleCat.of Aᵐᵒᵖ A) 1) ↔ ¬ DoubleCentralizer f) := by sorry

end OMA.S_mo_303158_c2
