-- corrects: mo-374599
import Mathlib

/-!
MathOverflow 374599. A sufficient degree condition for the proposed inclusion
is that the right and left terms have no cohomology in consecutive degrees
in that order. This includes triangles whose outer terms both have only even
cohomology, as well as the standard truncation triangles.
-/
namespace OMA.S_mo_374599_c2
open CategoryTheory Pretriangulated DerivedCategory Limits

noncomputable abbrev H (R : Type) [CommRing R] [HasDerivedCategory.{1} (ModuleCat.{0} R)] (i : ℤ) :=
  Plus.ι (C := ModuleCat.{0} R) ⋙ homologyFunctor (ModuleCat R) i

def ass (R : Type) [CommRing R] [HasDerivedCategory.{1} (ModuleCat.{0} R)] (X : Plus (ModuleCat.{0} R)) :=
  ⋃ i : ℤ, associatedPrimes R ((H R i).obj X)

theorem main : ∀ (R : Type) [CommRing R] [HasDerivedCategory.{1} (ModuleCat.{0} R)] [IsNoetherianRing R]
    (T : Triangle (Plus (ModuleCat.{0} R))), T ∈ distTriang _ →
    (∀ i : ℤ, IsZero ((H R (i - 1)).obj T.obj₃) ∨ IsZero ((H R i).obj T.obj₁)) →
    ass R T.obj₂ ⊆ ass R T.obj₁ ∪ ass R T.obj₃ := by sorry
end OMA.S_mo_374599_c2
