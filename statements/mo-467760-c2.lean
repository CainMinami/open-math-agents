-- corrects: mo-467760
import Mathlib

/-!
# Kan extensions under change of bicategory
https://mathoverflow.net/questions/467760

The question asks for general results. For the equipment approach see
D. Verity, *Enriched categories, internal categories and change of base*
(https://www.tac.mta.ca/tac/reprints/articles/20/tr20abs.html), and
S. R. Koudenburg, *Algebraic Kan extensions in double categories*
(https://www.tac.mta.ca/tac/volumes/30/5/30-05abs.html), on lifting
extensions through forgetful double functors.

Here is an independent general criterion using mates. Fix an extending
arrow i and a codomain c. Only the two indicated hom functors need right
adjoints. The Beck–Chevalley comparison tests preservation even when
extensions exist only sporadically. If all source extensions exist the
test is necessary too. Retracts of objects in the image of the second
right adjoint suffice to detect universality in the reverse direction.
-/
namespace OMA.S_mo_467760_c2
open CategoryTheory Bicategory

variable {B D : Type 1} [Bicategory.{0,0} B] [Bicategory.{0,0} D]
  {a b c : B}

def LeftKan (i : a ⟶ b) (f : a ⟶ c) (l : b ⟶ c) (η : f ⟶ i ≫ l) : Prop :=
  ∀ k : b ⟶ c, Function.Bijective (fun t : l ⟶ k => η ≫ (i ◁ t))

variable (F : Pseudofunctor B D) (i : a ⟶ b)
  {R : (F.obj a ⟶ F.obj c) ⥤ (a ⟶ c)}
  {S : (F.obj b ⟶ F.obj c) ⥤ (b ⟶ c)}

def comparison (A : F.mapFunctor a c ⊣ R) (H : F.mapFunctor b c ⊣ S) (k : F.obj b ⟶ F.obj c) :
    i ≫ S.obj k ⟶ R.obj (F.map i ≫ k) :=
  A.homEquiv _ _ ((F.mapComp i (S.obj k)).hom ≫ (F.map i ◁ H.counit.app k))

def ImageKan (f : a ⟶ c) (l : b ⟶ c) (η : f ⟶ i ≫ l) : Prop :=
  LeftKan (F.map i) (F.map f) (F.map l) (F.map₂ η ≫ (F.mapComp i l).hom)

theorem main : ∀ {B D : Type 1} [Bicategory.{0,0} B] [Bicategory.{0,0} D]
    (F : Pseudofunctor B D) {a b c : B} (i : a ⟶ b)
    {R : (F.obj a ⟶ F.obj c) ⥤ (a ⟶ c)} {S : (F.obj b ⟶ F.obj c) ⥤ (b ⟶ c)}
    (A : F.mapFunctor a c ⊣ R) (H : F.mapFunctor b c ⊣ S),
    ((∀ k, IsIso (comparison F i A H k)) →
      (∀ f l η, LeftKan i f l η → ImageKan F i (c := c) f l η) ∧
      ((∀ x : b ⟶ c, ∃ k, ∃ s : x ⟶ S.obj k, ∃ r : S.obj k ⟶ x, s ≫ r = 𝟙 x) →
        ∀ f l η, ImageKan F i (c := c) f l η → LeftKan i f l η)) ∧
    ((∀ f : a ⟶ c, ∃ l η, LeftKan i f l η) →
      (∀ f l η, LeftKan i f l η → ImageKan F i (c := c) f l η) →
      ∀ k, IsIso (comparison F i A H k)) := by sorry

end OMA.S_mo_467760_c2
