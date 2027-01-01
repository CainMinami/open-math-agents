-- corrects: mo-371576
import Mathlib

/-!
# Filled natural transformations
https://mathoverflow.net/questions/371576

这里回答原题的用途问题。两个逐箭头可填充的自然变换复合后，
沿任意余锥（包括任意子图表上的余锥）都能经过锥顶对应的常值图表分解。
因此源图表的余极限到目标图表的极限之间存在一个态射，逐点恢复复合变换。
若外侧两函子的对应箭头全正交，此分解在锥顶分量固定时唯一。
伪自然性在原题的普通范畴上按局部离散双范畴解释。
-/

namespace OMA.S_mo_371576_c2
open CategoryTheory Limits

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}

def Diagonal {A B U V : D} (i : A ⟶ B) (p : U ⟶ V)
    (a : A ⟶ U) (b : B ⟶ V) (d : B ⟶ U) : Prop :=
  i ≫ d = a ∧ d ≫ p = b

def Orthogonal {A B U V : D} (i : A ⟶ B) (p : U ⟶ V) : Prop :=
  ∀ (a : A ⟶ U) (b : B ⟶ V), i ≫ b = a ≫ p → ∃! d, Diagonal i p a b d

def Fillings (α : F ⟶ G) :=
  ∀ (X Y : C) (f : X ⟶ Y),
    { d // Diagonal (F.map f) (G.map f) (α.app X) (α.app Y) d }

def AcrossAllSquares (F G : C ⥤ D) : Prop :=
  ∀ (X Y : C) (f : X ⟶ Y), Orthogonal (F.map f) (G.map f)

def PseudoComponents (F G : C ⥤ D) (a : ∀ X, F.obj X ⟶ G.obj X) : Prop :=
  ∃ η : Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor,
    ∀ X : C, (η.app (.mk X)).as = a X

def Extensions {J : Type 1} [Category.{0} J] (K : J ⥤ C)
    (s : Cocone K) (α : F ⟶ G) :=
  { c : (Functor.const J).obj (F.obj s.pt) ⟶ K ⋙ G //
    ∀ j, Diagonal (F.map (s.ι.app j)) (G.map (s.ι.app j))
      (α.app (K.obj j)) (α.app s.pt) (c.app j) }

theorem main :
    (∀ {I E : Type 1} [Category.{0} I] [Category.{0} E] (P Q : I ⥤ E),
      (∀ a, PseudoComponents P Q a ↔
        ∀ (X Y : I) (f : X ⟶ Y), P.map f ≫ a Y = a X ≫ Q.map f) ∧
      (∀ α : P ⟶ Q,
        (AcrossAllSquares P Q → Nonempty (Fillings α) ∧ Subsingleton (Fillings α)) ∧
        (∀ (R : I ⥤ E) (β : Q ⟶ R), Nonempty (Fillings α) → Nonempty (Fillings β) →
          ∀ {J : Type 1} [Category.{0} J] (K : J ⥤ I) (s : Cocone K),
            Nonempty (Extensions K s (α ≫ β)) ∧
            (∀ [HasColimit (K ⋙ P)] [HasLimit (K ⋙ R)],
              ∃ u : colimit (K ⋙ P) ⟶ limit (K ⋙ R),
                ∀ j, colimit.ι (K ⋙ P) j ≫ u ≫ limit.π (K ⋙ R) j =
                  (α ≫ β).app (K.obj j)) ∧
            (AcrossAllSquares P R → Subsingleton (Extensions K s (α ≫ β)))))) ∧
    (∃ (I E : Type 1) (_instI : Category.{0} I) (_instE : Category.{0} E)
        (P Q : I ⥤ E) (α : P ⟶ Q), PseudoComponents P Q α.app ∧ ¬ Nonempty (Fillings α)) ∧
    (∃ (E : Type 1) (_instE : Category.{0} E) (A B U V : E)
        (i : A ⟶ B) (p : U ⟶ V) (a : A ⟶ U) (b : B ⟶ V),
        i ≫ b = a ≫ p ∧ (∃! d, Diagonal i p a b d) ∧ ¬ Orthogonal i p) := by sorry

end OMA.S_mo_371576_c2
