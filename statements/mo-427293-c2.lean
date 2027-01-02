-- corrects: mo-427293
import Mathlib

/-!
Are the morphisms of a star-autonomous category superfluous?, https://mathoverflow.net/questions/427293
Credit: @pankajarm
`main` works with closed monoidal categories, which include star-autonomous ones via `[x, y] = (x ⊗ y^*)^*` (the comment of
Mike Shulman notes that the question makes sense in this generality). `|x|` is the set of points `I ⟶ x`.
(1) Reconstruction: `C(x, y)` is in bijection with `|[x, y]|`, identities are the points `I ⟶ [x, x]`, and composition is the
product of points followed by the internal composition `[x, y] ⊗ [y, z] ⟶ [x, z]`, which is thus sufficient extra data.
(2) Faithfulness: a family of isomorphisms `F x ≅ G x` between lax monoidal functors that is compatible only with points and
with the comparison maps `F [x, y] ⟶ [F x, F y]` is automatically natural for all morphisms.
(3) Conservativity: if the comparison maps are isomorphisms and `|x| → |F x|` is bijective for all `x`, then `F` is fully
faithful, and it is an equivalence as soon as it is essentially surjective.
This is a partial answer: pre-star-autonomous categories, their coherence data and the forgetful functor are not formalised,
and it is not decided whether the internal composition is determined by the pre-star-autonomous structure alone.
-/

namespace OMA.S_mo_427293_c2

open CategoryTheory MonoidalCategory MonoidalClosed Functor.LaxMonoidal

variable {C D : Type} [Category.{0} C] [MonoidalCategory C] [MonoidalClosed C]
  [Category.{0} D] [MonoidalCategory D] [MonoidalClosed D]

/-- The point `I ⟶ [x, y]` naming a morphism `x ⟶ y`. -/
def name {x y : C} (f : x ⟶ y) : 𝟙_ C ⟶ (ihom x).obj y := curry ((ρ_ x).hom ≫ f)

/-- The action `|x| → |F x|` of a lax monoidal functor on points. -/
def onPoints (F : C ⥤ D) [F.LaxMonoidal] (x : C) (p : 𝟙_ C ⟶ x) : 𝟙_ D ⟶ F.obj x := ε F ≫ F.map p

/-- The comparison map `F [x, y] ⟶ [F x, F y]`. -/
def comparison (F : C ⥤ D) [F.LaxMonoidal] (x y : C) :
    F.obj ((ihom x).obj y) ⟶ (ihom (F.obj x)).obj (F.obj y) :=
  curry (μ F x ((ihom x).obj y) ≫ F.map ((ihom.ev x).app y))

theorem main : ∀ (C D : Type) [Category.{0} C] [MonoidalCategory C] [MonoidalClosed C]
    [Category.{0} D] [MonoidalCategory D] [MonoidalClosed D],
    ((∀ x y : C, Function.Bijective (name : (x ⟶ y) → _)) ∧
      (∀ x : C, name (𝟙 x) = curry (ρ_ x).hom) ∧
      ∀ (x y z : C) (f : x ⟶ y) (g : y ⟶ z),
        name (f ≫ g) = (λ_ (𝟙_ C)).inv ≫ (name f ⊗ₘ name g) ≫ MonoidalClosed.comp x y z) ∧
    (∀ (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] (α : ∀ x, F.obj x ≅ G.obj x),
      (∀ x p, onPoints F x p ≫ (α x).hom = onPoints G x p) →
      (∀ x y, comparison F x y ≫ (ihom (F.obj x)).map (α y).hom =
        (α ((ihom x).obj y)).hom ≫ comparison G x y ≫ (pre (α x).hom).app (G.obj y)) →
      ∀ (x y : C) (f : x ⟶ y), F.map f ≫ (α y).hom = (α x).hom ≫ G.map f) ∧
    (∀ (F : C ⥤ D) [F.LaxMonoidal], (∀ x y, IsIso (comparison F x y)) →
      (∀ x, Function.Bijective (onPoints F x)) →
      F.Full ∧ F.Faithful ∧ (F.EssSurj → F.IsEquivalence)) := by sorry

end OMA.S_mo_427293_c2
