-- corrects: mo-344406
import Mathlib

/-!
# Flatness of the Lie module of a flat group scheme over a DVR

https://mathoverflow.net/questions/344406

We use the infinitesimal definition of the underlying Lie module. For a local
base R with closed point s and identity section e, put A = 𝒪_{G,e(s)}.
Both R and the dual numbers over R are local. Thus a lift of e to the dual
numbers is determined on this stalk and is exactly a map
a ↦ ε(a) + t D(a), t² = 0, where ε is induced by e. Such a map is local
because reduction mod t detects units. The equations below express additivity,
the product rule and the requirement that the lift be over R. This works
without smoothness or affineness. Reductivity of the generic fibre is optional.
-/
namespace OMA.S_mo_344406_c2

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

def relativeDerivations {R A : Type} [CommRing R] [CommRing A]
    (u : R →+* A) (ε : A →+* R) : Submodule R (A → R) where
  carrier := {D | (∀ a b, D (a + b) = D a + D b) ∧
    (∀ a b, D (a * b) = ε a * D b + ε b * D a) ∧ ∀ r, D (u r) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro D E ⟨hD, pD, cD⟩ ⟨hE, pE, cE⟩
    refine ⟨fun a b => ?_, fun a b => ?_, fun r => ?_⟩
    · simp only [Pi.add_apply, hD, hE]
      ring
    · simp only [Pi.add_apply, pD, pE]
      ring
    · simp [cD, cE]
  smul_mem' := by
    rintro r D ⟨hD, pD, cD⟩
    refine ⟨fun a b => ?_, fun a b => ?_, fun x => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hD, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul, pD]
      ring
    · simp [cD]

noncomputable def lieModule (R : Type) [CommRing R] [IsLocalRing R]
    (G : Over (Spec (.of R))) [GrpObj G] :=
  let e : Spec (.of R) ⟶ G.left := η[G].left
  let x := e (IsLocalRing.closedPoint R)
  relativeDerivations
    (StructureSheaf.toStalk R (G.hom x) ≫ G.hom.stalkMap x).hom
    (Scheme.stalkClosedPointTo e).hom

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (G : Over (Spec (.of R))) [GrpObj G] [Flat G.hom],
    Module.Flat R ↥(lieModule R G) := by sorry

end OMA.S_mo_344406_c2
