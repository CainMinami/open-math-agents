-- corrects: mo-87810
import Mathlib

/-!
MathOverflow 87810, Lennart Meier, Extension by zero and quasi-coherence.
https://mathoverflow.net/questions/87810/extension-by-zero-and-quasi-coherence

A sufficient criterion on a ringed site. On the small étale site of X, U is the
object f and restriction to the slice is f*. Thus L is f! by its adjunction.
For a covering chart V, p and q project U × V to U and V. We require base
change for extension by zero and the following two local conditions.

* Every quasi-coherent module on U has a global presentation after restriction
  to U × V (as on affine charts).
* Sections of pulled-back modules over U × V split naturally into a family of
  sections on V. This is the sections formula for disjoint sheets over V.

These conditions are modeled on étale-local splitting over affine charts,
without a Galois group, a fixed degree, or a finiteness bound on the sheets.
-/

namespace OMA.S_mo_87810_c2

open CategoryTheory Limits SheafOfModules

variable {C : Type 1} [Category.{0} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} (R : Sheaf J RingCat.{0})

/-- Natural splitting of sections, tested on all module sheaves on the chart. -/
structure SplitSections {W V : C} (q : W ⟶ V) where
  sheets : Type
  split (N : SheafOfModules.{0} (R.over V)) :
    ((overMap R q).obj N).sections ≃ (sheets → N.sections)
  natural {N N' : SheafOfModules.{0} (R.over V)} (g : N ⟶ N')
    (s : ((overMap R q).obj N).sections) (i : sheets) :
    split N' (sectionsMap ((overMap R q).map g) s) i = sectionsMap g (split N s i)

variable [∀ X, HasSheafify (J.over X) AddCommGrpCat.{0}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{0}]
  [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{0}]
  [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{0}]

theorem main :
    ∀ (U : C) (L : SheafOfModules.{0} (R.over U) ⥤ SheafOfModules.{0} R)
    (_adj : L ⊣ overFunctor R U)
    {A : Type 1} (V : A → C) (cover : J.CoversTop V)
    (T : ∀ a, SheafOfModules.{0} (R.over (U ⨯ V a)) ⥤ SheafOfModules.{0} (R.over (V a)))
    (localAdj : ∀ a, T a ⊣ overMap R (prod.snd : U ⨯ V a ⟶ V a))
    (baseChange : ∀ a, L ⋙ overFunctor R (V a) ≅
      overMap R (prod.fst : U ⨯ V a ⟶ U) ⋙ T a)
    (split : ∀ a, SplitSections R (prod.snd : U ⨯ V a ⟶ V a))
    (charts : ∀ M : SheafOfModules.{0} (R.over U), M.IsQuasicoherent →
      ∀ a, Nonempty ((overMap R (prod.fst : U ⨯ V a ⟶ U)).obj M).Presentation),
    ∀ M : SheafOfModules.{0} (R.over U), M.IsQuasicoherent → (L.obj M).IsQuasicoherent := by sorry

end OMA.S_mo_87810_c2
