-- corrects: mo-510734
import Mathlib

/-!
Victor Boscaro 在 MathOverflow 510734 中询问左 Kan 延拓的单位逐点为单态的结构刻画。
对任意由 C 的对象和箭头标记的有向图，在每个顶点 i 上放置所有从 F(A i)
到 F(c) 的箭头，沿每条边按预复合连线。这是沿该图拉回逗号范畴投影所得的图。
判据要求从 C/c 到 F ↓ F(c) 的比较在每个这样的图上反映连通性。
顶点可以重复标记，边集无需满足复合封闭性。
-/

open CategoryTheory

namespace OMA.S_mo_510734_c2

variable {C D : Type} [SmallCategory C] [SmallCategory D]

def HasMonicUnit (F : C ⥤ D) : Prop :=
  ∀ (X : C ⥤ Type) (c : C), Mono ((F.lanUnit.app X).app c)

def Step (F : C ⥤ D) {I : Type} (A : I → C)
    (E : ∀ i j, (A i ⟶ A j) → Prop) (d : D)
    (p q : Σ i, F.obj (A i) ⟶ d) : Prop :=
  ∃ (i j : I) (f : A i ⟶ A j) (g : F.obj (A j) ⟶ d),
    E i j f ∧ p = ⟨i, F.map f ≫ g⟩ ∧ q = ⟨j, g⟩

def ReflectsZigzags (F : C ⥤ D) : Prop :=
  ∀ (I : Type) (A : I → C) (E : ∀ i j, (A i ⟶ A j) → Prop)
    (c : C) (i j : I) (u : A i ⟶ c) (v : A j ⟶ c),
    Relation.EqvGen (Step F A E (F.obj c)) ⟨i, F.map u⟩ ⟨j, F.map v⟩ →
    Relation.EqvGen (Step (𝟭 C) A E c) ⟨i, u⟩ ⟨j, v⟩

theorem main :
    (∀ {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D),
      (HasMonicUnit F ↔ ReflectsZigzags F) ∧
      (F.Full ∧ F.Faithful → HasMonicUnit F) ∧ (HasMonicUnit F → F.Faithful)) ∧
    (∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (F : C ⥤ D),
      HasMonicUnit F ∧ ¬ F.Full) ∧
    (∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (F : C ⥤ D),
      F.Faithful ∧ ¬ HasMonicUnit F) := by sorry

end OMA.S_mo_510734_c2
