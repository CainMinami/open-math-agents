-- corrects: mo-498332
import Mathlib

/-!
针对原题所举的判别问题，先只给出对象函数和在源变量自然的同态集双射。
再固定伴随的一侧，描述另一侧所有可能的函子，等号是函子的严格相等。
逐对象选择的自同构无需满足自然性。
https://mathoverflow.net/questions/498332
-/

namespace OMA.S_mo_498332_c2
open CategoryTheory

def twist {A B : Type} [Category.{0} A] [Category.{0} B]
    (F : A ⥤ B) (a : ∀ X, F.obj X ≅ F.obj X) : A ⥤ B where
  obj := F.obj
  map {X Y} f := (a X).inv ≫ F.map f ≫ (a Y).hom
  map_id := by intro X; simp
  map_comp := by intros; simp

theorem main :
    ∀ {C D : Type} [Category.{0} C] [Category.{0} D], Skeletal C → Skeletal D →
    ∀ L : C ⥤ D,
    (L.IsLeftAdjoint ↔ ∃! r : D → C,
      ∃ e : ∀ X Y, (L.obj X ⟶ Y) ≃ (X ⟶ r Y),
        ∀ (X' X : C) (Y : D) (f : X' ⟶ X) (g : L.obj X ⟶ Y),
          e X' Y (L.map f ≫ g) = f ≫ e X Y g) ∧
    (∀ R : D ⥤ C, (L ⊣ R) →
      (∀ S : D ⥤ C, Nonempty (L ⊣ S) ↔ ∃ a, S = twist R a) ∧
      (∀ K : C ⥤ D, Nonempty (K ⊣ R) ↔ ∃ b, K = twist L b)) := by sorry

end OMA.S_mo_498332_c2
