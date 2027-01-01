-- corrects: mo-295473
import Mathlib

/-!
MathOverflow 295473. Work after choosing the algebraization X, with i the
closed fibre. The result holds along any closed immersion, independently
of the hypotheses used to obtain the algebraization.

Use the functor of points of formal completion (Stacks Project, tag 0AIX).
A test scheme need not be reduced. Only the support condition is topological,
and the sections are actual scheme morphisms, retaining all infinitesimal data.
Restriction to a formal open requires those morphisms to avoid its closed
complement. The isomorphism below is required to commute with the maps to X.
-/

open AlgebraicGeometry CategoryTheory Opposite

namespace OMA.S_mo_295473_c2

def supported (X : Scheme.{0}) (S : Set X) : Scheme.{0}ᵒᵖ ⥤ Type 0 where
  obj T := {f : T.unop ⟶ X // ∀ t, f t ∈ S}
  map g := TypeCat.ofHom fun f => ⟨g.unop ≫ f.val, fun t => f.property (g.unop t)⟩
  map_id := by intros; apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; exact Category.id_comp _
  map_comp := by intros; apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext; exact Category.assoc _ _ _

def completion {X : Scheme.{0}} (C : Set X) (U : X.Opens) :=
  supported U.toScheme (U.ι ⁻¹' C)

def formalOpen {X X₀ : Scheme.{0}} (i : X₀ ⟶ X) (V : X₀.Opens) :=
  supported X (Set.range i \ i '' ((V : Set X₀)ᶜ))

theorem main :
    ∀ {X X₀ : Scheme.{0}} (i : X₀ ⟶ X) [IsClosedImmersion i] (V : X₀.Opens),
      ∃ U : X.Opens, (U : Set X) = (i '' ((V : Set X₀)ᶜ))ᶜ ∧
        ∃ e : completion (Set.range i) U ≅ formalOpen i V,
          ∀ (T : Scheme.{0}ᵒᵖ) (f : (completion (Set.range i) U).obj T),
            (e.hom.app T f).val = f.val ≫ U.ι := by sorry

end OMA.S_mo_295473_c2
