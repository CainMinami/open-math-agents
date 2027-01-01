-- corrects: mo-356503
import Mathlib

/-! # Relative completeness of a relative cocompletion
https://mathoverflow.net/questions/356503

A sufficient condition is simultaneous generation of diagrams. For each Φ-shape,
every diagram valued in the Ψ-closure must itself belong to the Ψ-closure
of the original diagrams in the functor category. This requires compatibility
with all arrows, and allows iterated colimits. It only concerns presentations,
without imposing any limit condition on the completed subcategory.
-/

namespace OMA.S_mo_356503_c2
open CategoryTheory CategoryTheory.Limits

/-- Least object property containing P and closed under the indicated colimits. -/
def completion {C : Type 1} [Category.{0} C] {B : Type 1}
    (K : B → Type) [∀ t, Category.{0} (K t)] (P : ObjectProperty C) :
    ObjectProperty C := fun X =>
  ∀ Q : ObjectProperty C, P ≤ Q → (∀ t, Q.IsClosedUnderColimitsOfShape (K t)) → Q X

theorem main : ∀ {C : Type 1} [Category.{0} C] {A B : Type 1}
    (J : A → Type) (K : B → Type)
    [∀ s, Category.{0} (J s)] [∀ t, Category.{0} (K t)]
    [∀ s, HasLimitsOfShape (J s) C] [∀ t, HasColimitsOfShape (K t) C]
    [∀ s t, PreservesColimitsOfShape (K t) (lim (J := J s) (C := C))]
    (P : ObjectProperty C) [∀ s, P.IsClosedUnderLimitsOfShape (J s)],
    (∀ s (F : J s ⥤ C), (∀ j, completion K P (F.obj j)) →
      completion K (fun G : J s ⥤ C => ∀ j, P (G.obj j)) F) →
    ∀ s, HasLimitsOfShape (J s) (completion K P).FullSubcategory := by sorry

end OMA.S_mo_356503_c2
