-- corrects: mo-504415
import Mathlib

/-!
Direct and inverse images of internal derived Hom sheafs, https://mathoverflow.net/questions/504415
Credit: @pankajarm
Setting: `L : C ⥤ D` is a strong monoidal functor between closed monoidal categories with a right adjoint `R`. In the
question `C = D(Y)`, `D = D(X)`, `L = i^*`, `R = Ri_*`, and the internal Homs are the derived ones. `can1` and `can2` are
the two canonical comparison morphisms, written out from the adjunction, the tensor comparison and evaluation.
`main` proves: (1) `can1 : R[LF, G] ⟶ [F, RG]` is always an isomorphism; (2) `can2 : L[F, RG] ⟶ [LF, G]` is the adjoint
transpose of the inverse of `can1`, in the form `L(can1) ≫ can2 = counit`; (3) `can2` is an isomorphism for all `F`, `G`
if and only if `R` is fully faithful. So the two questions are not equivalent in general, and the second one is positive
exactly when `i^* Ri_* = id`, as for the sheafification case of the question.
What is not done here: the theorem is about any such pair of closed monoidal categories; that derived categories of
sheaves with `i^*`, `Ri_*` form one is the standard theory and is not formalized.
-/

namespace OMA.S_mo_504415_c2

open CategoryTheory MonoidalCategory

/-- The first comparison `R[LF, G] ⟶ [F, RG]`: transpose of `F ⊗ R[LF, G] ⟶ RG`, itself the transpose of
`L(F ⊗ R[LF, G]) ≅ LF ⊗ LR[LF, G] ⟶ LF ⊗ [LF, G] ⟶ G`. -/
noncomputable def can1 {C D : Type 1} [Category.{0} C] [Category.{0} D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalClosed C] [MonoidalClosed D] (L : C ⥤ D) (R : D ⥤ C) [L.Monoidal] (adj : L ⊣ R) (F : C) (G : D) :
    R.obj ((ihom (L.obj F)).obj G) ⟶ (ihom F).obj (R.obj G) :=
  MonoidalClosed.curry (adj.homEquiv (F ⊗ R.obj ((ihom (L.obj F)).obj G)) G
    (Functor.OplaxMonoidal.δ L F _ ≫ L.obj F ◁ adj.counit.app ((ihom (L.obj F)).obj G) ≫ (ihom.ev (L.obj F)).app G))

/-- The second comparison `L[F, RG] ⟶ [LF, G]`: transpose of
`LF ⊗ L[F, RG] ≅ L(F ⊗ [F, RG]) ⟶ LRG ⟶ G`. -/
noncomputable def can2 {C D : Type 1} [Category.{0} C] [Category.{0} D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalClosed C] [MonoidalClosed D] (L : C ⥤ D) (R : D ⥤ C) [L.Monoidal] (adj : L ⊣ R) (F : C) (G : D) :
    L.obj ((ihom F).obj (R.obj G)) ⟶ (ihom (L.obj F)).obj G :=
  MonoidalClosed.curry
    (Functor.LaxMonoidal.μ L F _ ≫ L.map ((ihom.ev F).app (R.obj G)) ≫ adj.counit.app G)

theorem main : ∀ (C D : Type 1) [Category.{0} C] [Category.{0} D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalClosed C] [MonoidalClosed D] (L : C ⥤ D) (R : D ⥤ C) [L.Monoidal] (adj : L ⊣ R),
    (∀ F G, IsIso (can1 L R adj F G)) ∧
    (∀ F G, L.map (can1 L R adj F G) ≫ can2 L R adj F G = adj.counit.app _) ∧
    ((∀ F G, IsIso (can2 L R adj F G)) ↔ R.Full ∧ R.Faithful) := by sorry

end OMA.S_mo_504415_c2
