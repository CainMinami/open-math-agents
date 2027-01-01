-- corrects: mo-250325
import Mathlib

/-!
MathOverflow 250325. The proposed discrete tensor need not exist, and even
the underlying cotriple need not preserve the terminal presheaf. The second
observation works independently, using the labelled coproduct of representables.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_250325_c2

variable {C : Type} [SmallCategory C]

/-- The presheaf π₍#₎π* A, written as a sum over objects and labels. -/
def G (A : Cᵒᵖ ⥤ Type) : Cᵒᵖ ⥤ Type where
  obj U := Σ T : C, A.obj (op T) × (U.unop ⟶ T)
  map f := ↾fun ⟨T, a, g⟩ => ⟨T, a, f.unop ≫ g⟩
  map_id := by intros; apply ConcreteCategory.hom_ext; intro x; simp
  map_comp := by intros; apply ConcreteCategory.hom_ext; intro x; simp

def counit (A : Cᵒᵖ ⥤ Type) (U : C) (z : (G A).obj (op U)) : A.obj (op U) :=
  A.map z.2.2.op z.2.1

/-- Naturality of a component family from yX × A to B. -/
def NaturalFamily (X : C) (A B : Cᵒᵖ ⥤ Type)
    (a : ∀ U : C, (U ⟶ X) → A.obj (op U) → B.obj (op U)) : Prop :=
  ∀ (U V : C) (f : V ⟶ U) (x : U ⟶ X) (b : A.obj (op U)),
    B.map f.op (a U x b) = a V (f ≫ x) (A.map f.op b)

theorem main :
    (∃ (D : Type) (_ : SmallCategory D) (_ : HasFiniteProducts D)
      (P : D → D → D) (p : ∀ X Y, P X Y ⟶ X) (q : ∀ X Y, P X Y ⟶ Y),
      (∀ X Y, Nonempty (IsLimit (BinaryFan.mk (p X Y) (q X Y)))) ∧
      (¬ ∃ M : MonoidalCategory (Discrete D),
        Nonempty (@SymmetricCategory (Discrete D) _ M) ∧
        ∀ X Y : D, @MonoidalCategoryStruct.tensorObj (Discrete D) _ M.toMonoidalCategoryStruct
          (Discrete.mk X) (Discrete.mk Y) = Discrete.mk (P X Y)) ∧
      ¬ Nonempty (IsTerminal (G ((Functor.const Dᵒᵖ).obj Unit)))) ∧
    ∀ (E : Type) [SmallCategory E] [HasFiniteProducts E]
      (X : E) (A B : Eᵒᵖ ⥤ Type)
      (a : ∀ U : E, (U ⟶ X) → A.obj (op U) → B.obj (op U)),
      NaturalFamily X A B a →
      ∃ b : ∀ U : E, (U ⟶ X) → (G A).obj (op U) → (G B).obj (op U),
        NaturalFamily X (G A) (G B) b ∧
        (∀ (U T : E) (x : U ⟶ X) (t : A.obj (op T)) (g : U ⟶ T),
          b U x ⟨T, t, g⟩ =
            ⟨X ⨯ T, a (X ⨯ T) prod.fst (A.map prod.snd.op t), prod.lift x g⟩) ∧
        ∀ (U : E) (x : U ⟶ X) (z : (G A).obj (op U)),
          counit B U (b U x z) = a U x (counit A U z) := by sorry

end OMA.S_mo_250325_c2
