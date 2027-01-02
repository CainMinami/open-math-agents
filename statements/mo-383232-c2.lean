-- corrects: mo-383232
import Mathlib

/-!
Which limits distribute over which colimits in Set? How about in Spaces?, https://mathoverflow.net/questions/383232
Credit: @pankajarm
Partial answer: the basic case, arbitrary products over arbitrary coproducts in `Set` (`Type`). For any
index set `I`, sets `J i` and sets `X i j`, the canonical map
`∐_{f ∈ ∏ J i} ∏_i X i (f i) ⟶ ∏_i ∐_{j ∈ J i} X i j` (built from `Sigma.desc` and `Pi.lift`) is an
isomorphism. Other colimit shapes (coequalizers, pushouts, filtered colimits), general limits (sections
of a family of diagrams), and the ∞-category of spaces are not covered.
-/

namespace OMA.S_mo_383232_c2
open CategoryTheory CategoryTheory.Limits

/-- The canonical distributivity map for products over coproducts in `Type`. -/
noncomputable def distrib (I : Type) (J : I → Type) (X : ∀ i, J i → Type) :
    (∐ fun f : (∀ i, J i) => ∏ᶜ fun i => X i (f i)) ⟶ ∏ᶜ fun i => ∐ fun j => X i j :=
  Sigma.desc fun f => Pi.lift fun i => Pi.π (fun i => X i (f i)) i ≫ Sigma.ι (X i) (f i)

theorem main : ∀ (I : Type) (J : I → Type) (X : ∀ i, J i → Type), IsIso (distrib I J X) := by
  sorry

end OMA.S_mo_383232_c2
