-- corrects: mo-426532
import Mathlib

/-!
MathOverflow 426532. 对每个 Z，沿 L.op 对可表预层 C(-, Z) 作右 Kan 延拓。
其在 Y 处的值用自然变换 D(L-, Y) ⟶ C(-, Z) 显式表示。
判据要求这些预层把指定形状的余极限变为极限，即相容族有唯一延拓。
-/

namespace OMA.S_mo_426532_c2

open CategoryTheory Limits

universe u v s t a b

variable {C : Type u} [Category.{v} C] {D : Type s} [Category.{t} D]

structure Probe (L : C ⥤ D) (Z : C) (Y : D) where
  app : ∀ X : C, (L.obj X ⟶ Y) → (X ⟶ Z)
  natural : ∀ {X X' : C} (f : X' ⟶ X) (g : L.obj X ⟶ Y),
    app X' (L.map f ≫ g) = f ≫ app X g

def Probe.pull {L : C ⥤ D} {Z : C} {Y Y' : D} (p : Probe L Z Y) (f : Y' ⟶ Y) :
    Probe L Z Y' where
  app X g := p.app X (g ≫ f)
  natural h g := by rw [Category.assoc, p.natural]

def ExtensionTest (L : C ⥤ D) (J : Type*) [Category* J] : Prop :=
  ∀ (F : J ⥤ D) (c : Cocone F), IsColimit c →
    ∀ (Z : C) (p : ∀ j, Probe L Z (F.obj j)),
      (∀ {i j : J} (f : i ⟶ j), (p j).pull (F.map f) = p i) →
      ∃! q : Probe L Z c.pt, ∀ j, q.pull (c.ι.app j) = p j

theorem main :
    ∀ (Φ : ∀ J : Type a, Category.{b} J → Prop)
      (C : Type u) [Category.{v} C] (D : Type s) [Category.{t} D]
      (L : C ⥤ D) (R : D ⥤ C), (L ⊣ R) →
      ((∀ (J : Type a) [h : Category.{b} J], Φ J h → PreservesColimitsOfShape J R) ↔
       (∀ (J : Type a) [h : Category.{b} J], Φ J h → ExtensionTest L J)) := by
  sorry

end OMA.S_mo_426532_c2
