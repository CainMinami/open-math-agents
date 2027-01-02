-- corrects: mo-355337
import Mathlib

/-!
Is having no rational point always witnessed over a place?, https://mathoverflow.net/questions/355337
Credit: @pankajarm

The parent allows "projective" schemes of infinite type over ℚ and was refuted with one of them. Here we prove the
positive cases indicated in the comments, for proper ℚ-schemes, which include all projective varieties over ℚ.
(1) If a place of K/ℚ has a residue field L that embeds into K over ℚ, then a proper ℚ-scheme has a K-point if and only
if it has an L-point. The direction from K to L is the valuative criterion and holds for every place.
(2) Hence for K = L(t), with L any finitely generated extension of ℚ, the answer to the question is yes, with one place
that works for all Y at once: its residue field is L, of smaller transcendence degree.
This is a partial answer: fields K that have no such place, for instance function fields of curves without a rational
point, are not covered. The idea is from the comments of GTA and François Brunault.
-/

namespace OMA.S_mo_355337_c2

open AlgebraicGeometry CategoryTheory

/-- A place of `K/ℚ` with residue field `L`: a valuation ring `ring` of `K` containing `ℚ` and a surjective ring
homomorphism to `L` that kills the inverses of the elements outside `ring`. -/
structure Place (K L : Type) [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] where
  ring : ValuationSubring K
  rat_mem : ∀ r : ℚ, algebraMap ℚ K r ∈ ring
  toHom : ring →+* L
  map_inv : ∀ x : K, x ∉ ring → ∀ h : x⁻¹ ∈ ring, toHom ⟨x⁻¹, h⟩ = 0
  surjective : Function.Surjective toHom

/-- The ℚ-scheme `w : Y ⟶ Spec ℚ` has an `F`-rational point. -/
def HasPoint {Y : Scheme.{0}} (w : Y ⟶ Spec (.of ℚ)) (F : Type) [Field F] [Algebra ℚ F] : Prop :=
  ∃ f : Spec (.of F) ⟶ Y, f ≫ w = Spec.map (CommRingCat.ofHom (algebraMap ℚ F))

theorem main :
    (∀ (K L : Type) [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L], Nonempty (Place K L) →
      ∀ (Y : Scheme.{0}) (w : Y ⟶ Spec (.of ℚ)) [IsProper w],
        (HasPoint w K → HasPoint w L) ∧
        (Nonempty (L →ₐ[ℚ] K) → (HasPoint w K ↔ HasPoint w L))) ∧
    (∀ (L : Type) [Field L] [Algebra ℚ L] [Algebra.EssFiniteType ℚ L],
      Algebra.trdeg ℚ L < Algebra.trdeg ℚ (RatFunc L) ∧ Nonempty (Place (RatFunc L) L) ∧
      ∀ (Y : Scheme.{0}) (w : Y ⟶ Spec (.of ℚ)) [IsProper w],
        ¬ HasPoint w (RatFunc L) ↔ ¬ HasPoint w L) := by sorry

end OMA.S_mo_355337_c2
