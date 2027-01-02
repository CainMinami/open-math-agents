-- corrects: mo-181188
import Mathlib

/-!
MathOverflow 181188. We test the retracted assertion in spaces, with derived
products on BOTH sides. A simplicial diagram of spaces is presented by a
bisimplicial set with Kan rows. Its homotopy colimit is its diagonal.
The diagonal of the rowwise product is definitionally the product of
diagonals. For the other order we must replace each diagonal by a Kan
complex first. We ask whether the resulting comparison can always be a
weak equivalence, even allowing the replacements to be chosen freely.
-/
namespace OMA.S_mo_181188_c2
open CategoryTheory

abbrev D := SimplexCategoryᵒᵖ
abbrev Diagram := D × D ⥤ Type
abbrev row (B : Diagram) (k : D) : SSet.{0} := CategoryTheory.Prod.sectR k D ⋙ B
abbrev realization (B : Diagram) : SSet.{0} := Functor.diag D ⋙ B

abbrev product {I : Type} (X : I → SSet.{0}) : SSet.{0} where
  obj k := ∀ i, (X i).obj k
  map f := TypeCat.ofHom (fun a i => (X i).map f (a i))
  map_id k := by ext a i; simp
  map_comp f g := by ext a i; simp

def comparison {I : Type} {X R : I → SSet.{0}} (f : ∀ i, X i ⟶ R i) :
    product X ⟶ product R where
  app k := TypeCat.ofHom (fun a i => (f i).app k (a i))
  naturality k l g := by
    ext a i
    exact ConcreteCategory.congr_hom ((f i).naturality g) (a i)

/-- Test weak equivalences by bijectivity on homotopy classes into every
Kan complex. We record the equivalent test's consequence on components
explicitly as well. Homotopy into a Kan target is an equivalence relation. -/
def IsWeak {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  Function.Bijective (SSet.mapπ₀ f) ∧
  ∀ Z : SSet.{0}, SSet.KanComplex Z →
    (∀ u : X ⟶ Z, ∃ v : Y ⟶ Z, Nonempty (SSet.Homotopy (f ≫ v) u)) ∧
    (∀ v w : Y ⟶ Z, Nonempty (SSet.Homotopy (f ≫ v) (f ≫ w)) →
      Nonempty (SSet.Homotopy v w))

theorem main : ∀ (I : Type) (B : I → Diagram),
    (∀ i k, SSet.KanComplex (row (B i) k)) →
    ∃ (R : I → SSet.{0}) (f : ∀ i, realization (B i) ⟶ R i),
      (∀ i, SSet.KanComplex (R i) ∧ IsWeak (f i)) ∧ IsWeak (comparison f) := by sorry

end OMA.S_mo_181188_c2
