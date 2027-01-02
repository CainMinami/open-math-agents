-- corrects: mo-445397
import Mathlib

/-!
Monoidal structure on simplical model category of chain complexes,
https://mathoverflow.net/questions/445397
Credit: @pankajarm
Detail behind Maxime Ramzi's comment that `const ⊣ ev₀` is monoidal for the pointwise ("objectwise") tensor.
For an index category `J` with initial object `z` and any monoidal category `M` with objects in `Type 1` and homs in
`Type` (so `M = Ch(k)` is allowed, unlike in the parent, where `M` is small): `const ⊣ ev_z` is an adjunction whose
hom-bijection is `φ ↦ φ_z`, with inverse `f ↦ (f ≫ Y(z ⟶ j))_j`; the pointwise tensor of two constant functors sends
every morphism to the identity; and the bijection carries tensor products to tensor products. Conversely, if
`const ⊣ ev_z` on `Type`-valued functors, then `z` is initial. In `Δᵒᵖ` the object `[n]` is initial iff `n = 0`, so this
applies to simplicial objects with `ev₀`, and to no other `ev_n`.
Background result: it is the plain category-level statement. The model structures, the Bousfield localization at
realization equivalences and the pushout-product axiom -- the question itself -- are not covered, nor is Day convolution.
-/

open CategoryTheory CategoryTheory.MonoidalCategory

namespace OMA.S_mo_445397_c2

/-- From `z` there is exactly one morphism to each object. -/
def IsInitialObj {J : Type} [SmallCategory J] (z : J) : Prop :=
  (∀ j : J, Nonempty (z ⟶ j)) ∧ ∀ (j : J) (f g : z ⟶ j), f = g

theorem main :
    (∀ (J : Type) [SmallCategory J] (M : Type 1) [Category.{0} M] [MonoidalCategory M] (z : J),
      IsInitialObj z →
      (∃ adj : Functor.const J ⊣ (evaluation J M).obj z,
        (∀ (X : M) (Y : J ⥤ M) (φ : (Functor.const J).obj X ⟶ Y),
          adj.homEquiv X Y φ = φ.app z) ∧
        ∀ (X : M) (Y : J ⥤ M) (f : X ⟶ Y.obj z) (j : J) (u : z ⟶ j),
          ((adj.homEquiv X Y).symm f).app j = f ≫ Y.map u) ∧
      (∀ (X X' : M) (j k : J) (f : j ⟶ k),
        ((Functor.const J).obj X ⊗ (Functor.const J).obj X').map f = 𝟙 (X ⊗ X')) ∧
      (∀ (X X' : M) (Y Y' : J ⥤ M) (φ : (Functor.const J).obj X ⟶ Y)
          (φ' : (Functor.const J).obj X' ⟶ Y'),
        (φ ⊗ₘ φ').app z = φ.app z ⊗ₘ φ'.app z)) ∧
    (∀ (J : Type) [SmallCategory J] (z : J),
      Nonempty ((Functor.const J : Type ⥤ J ⥤ Type) ⊣ (evaluation J Type).obj z) → IsInitialObj z) ∧
    (∀ n : ℕ, IsInitialObj (Opposite.op (SimplexCategory.mk n)) ↔ n = 0) := by
  sorry

end OMA.S_mo_445397_c2
