-- corrects: mo-490068
import Mathlib

/-!
MathOverflow 490068. We give two answers to the existence question.
For categorical values we use a common target with natural comparisons
which are mates under the adjunction. On the two images these comparisons
are invertible for idempotent adjunctions, giving condition (2').
For numerical values we characterize exactly when the original bounds
and reflection can coexist, and require a finite-valued non-posetal example.
-/
namespace OMA.S_mo_490068_c2
open CategoryTheory
variable {C D : Type} [Category.{0} C] [Category.{0} D] {F : C ⥤ D} {G : D ⥤ C}

def CategoricalDegrees (A : F ⊣ G) : Prop :=
  ∃ (I : C ⥤ C × D) (J : D ⥤ C × D) (a : I ⟶ F ⋙ J) (b : G ⋙ I ⟶ J),
    (∀ ⦃X Y⦄ (f : X ⟶ Y), IsIso (I.map f) ↔ IsIso f) ∧
    (∀ ⦃X Y⦄ (f : X ⟶ Y), IsIso (J.map f) ↔ IsIso f) ∧
    (∀ X, a.app X = I.map (A.unit.app X) ≫ b.app (F.obj X)) ∧
    (∀ Y, b.app Y = a.app (G.obj Y) ≫ J.map (A.counit.app Y)) ∧
    (∀ X, IsIso (a.app X) ↔ IsIso (A.unit.app X)) ∧
    (∀ Y, IsIso (b.app Y) ↔ IsIso (A.counit.app Y))

structure Degree (E : Type) [Category.{0} E] where
  val : {X Y : E} → (X ⟶ Y) → ℕ∞
  pos : ∀ {X Y} (f : X ⟶ Y), 1 ≤ val f
  comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), val (f ≫ g) = val f * val g
  one : ∀ {X Y} (f : X ⟶ Y), val f = 1 ↔ IsIso f

def Bounds (L : C ⥤ D) (R : D ⥤ C) (I : Degree C) (J : Degree D) : Prop :=
  (∀ ⦃X Y⦄ (f : X ⟶ Y), J.val (L.map f) ≤ I.val f) ∧
  (∀ ⦃X Y⦄ (f : X ⟶ Y), I.val (R.map f) ≤ J.val f)

def NoProperRetracts (E : Type) [Category.{0} E] : Prop :=
  ∀ ⦃X Y : E⦄ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X → IsIso f ∧ IsIso g

def Classification (A : F ⊣ G) : Prop :=
  ((∃ I J, Bounds F G I J) ↔ NoProperRetracts C ∧ NoProperRetracts D) ∧
  (∀ I J, Bounds F G I J →
    (∀ X, IsIso (A.counit.app (F.obj X))) ∧
    (∀ Y, IsIso (A.unit.app (G.obj Y))) ∧
    (∀ ⦃X Y⦄ (f : X ⟶ Y), J.val (F.map f) = I.val (G.map (F.map f))) ∧
    (∀ ⦃X Y⦄ (g : X ⟶ Y), I.val (G.map g) = J.val (F.map (G.map g))))

def FiniteExample : Prop :=
  ∃ (E : Type) (_ : Category.{0} E) (L R : E ⥤ E) (_ : L ⊣ R) (I : Degree E),
    Bounds L R I I ∧ (∀ ⦃X Y⦄ (f : X ⟶ Y), I.val f < ⊤) ∧
    (∃ (X : E) (f : X ⟶ X), 1 < I.val f) ∧
    (∃ (X Y : E) (f : X ⟶ Y), I.val (L.map f) < I.val f ∧ I.val (R.map f) < I.val f)

theorem main :
    (∀ {C D : Type} [Category.{0} C] [Category.{0} D] {F : C ⥤ D} {G : D ⥤ C}
      (A : F ⊣ G), CategoricalDegrees A ∧ Classification A) ∧ FiniteExample := by sorry

end OMA.S_mo_490068_c2
