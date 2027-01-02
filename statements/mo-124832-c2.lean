-- corrects: mo-124832
import Mathlib

namespace OMA.S_mo_124832_c2
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

/-! 将逐对象给出的泛箭头组装成伴随，保留指定的对象函数。 -/
def Assembly {A B : Type} [Category.{0} A] [Category.{0} B] (U : B ⥤ A)
    (L R : A → B) : Prop :=
  (∃ S : A ⥤ B, S.obj = L ∧ Nonempty (S ⊣ U)) ∧
  (∃ T : A ⥤ B, T.obj = R ∧ Nonempty (U ⊣ T))

def Universal {A B : Type} [Category.{0} A] [Category.{0} B] (U : B ⥤ A)
    (L R : A → B) (η : ∀ a, a ⟶ U.obj (L a)) (ε : ∀ a, U.obj (R a) ⟶ a) : Prop :=
  (∀ a b, Function.Bijective (fun f : L a ⟶ b => η a ≫ U.map f)) ∧
  (∀ a b, Function.Bijective (fun f : b ⟶ R a => U.map f ≫ ε a))

/-! 只要求逐点的余锥和锥具有泛性质，无需预先给出关于 H 的函子性。 -/
def LocalData {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (F : D ⥤ E) (L R : (D ⥤ C) → (E ⥤ C))
    (η : ∀ H, H ⟶ F ⋙ L H) (ε : ∀ H, F ⋙ R H ⟶ H) : Prop :=
  (∀ H X, Nonempty (IsColimit ((LeftExtension.mk (L H) (η H)).coconeAt X))) ∧
  (∀ H X, Nonempty (IsLimit ((RightExtension.mk (R H) (ε H)).coneAt X)))

theorem main :
    (∀ (A B : Type) [Category.{0} A] [Category.{0} B] (U : B ⥤ A)
      (L R : A → B) (η : ∀ a, a ⟶ U.obj (L a)) (ε : ∀ a, U.obj (R a) ⟶ a),
      Universal U L R η ε → Assembly U L R) ∧
    ∀ (C D E : Type) [Category.{0} C] [Category.{0} D] [Category.{0} E] (F : D ⥤ E)
      [∀ X, HasColimitsOfShape (CostructuredArrow F X) C]
      [∀ X, HasLimitsOfShape (StructuredArrow X F) C],
      (∃ (L R : (D ⥤ C) → (E ⥤ C)) (η : ∀ H, H ⟶ F ⋙ L H)
        (ε : ∀ H, F ⋙ R H ⟶ H), LocalData F L R η ε) ∧
      (∀ (L R : (D ⥤ C) → (E ⥤ C)) (η : ∀ H, H ⟶ F ⋙ L H)
        (ε : ∀ H, F ⋙ R H ⟶ H), LocalData F L R η ε →
        Universal ((whiskeringLeft D E C).obj F) L R η ε ∧
        Assembly ((whiskeringLeft D E C).obj F) L R) := by sorry

end OMA.S_mo_124832_c2
