-- corrects: mo-470174
import Mathlib

/-!
MathOverflow 470174. Take C to be smooth manifolds and X,Y the nerves of
Lie groupoids. The input θ is the simplicial homotopy on nerves, whose
i-th prism inserts the component of the given natural transformation
after i arrows mapped by f and before the remaining arrows mapped by g.

A chain complex in Abᵒᵖ encodes a cochain complex in Ab. Its alternating
face differential here is the Čech differential. Mathlib orders the
endpoints so that the unsigned-first prism sum gives g* - f*, hence
the minus sign on the homotopy for f* - g*. For forms each summand
pulls back along a whole smooth prism map, including its tangent map
on arguments of the form. No point evaluation operation on F is needed.
-/
namespace OMA.S_mo_470174_c2
open CategoryTheory AlgebraicTopology

theorem main : ∀ (C : Type 1) [Category.{0} C]
    (X Y : SimplicialObject C) (f g : X ⟶ Y)
    (θ : SimplicialObject.Homotopy f g) (F : Cᵒᵖ ⥤ AddCommGrpCat.{0}),
    let W := (SimplicialObject.whiskering C AddCommGrpCat.{0}ᵒᵖ).obj F.rightOp
    let A := alternatingFaceMapComplex AddCommGrpCat.{0}ᵒᵖ
    ∃ H : Homotopy (A.map (W.map f)) (A.map (W.map g)),
      ∀ p : ℕ, (H.hom p (p + 1)).unop =
        -∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • F.map (θ.h i).op := by sorry

end OMA.S_mo_470174_c2
