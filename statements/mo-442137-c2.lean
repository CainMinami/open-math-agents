-- corrects: mo-442137
import Mathlib

/-!
# 用哪一种刻画更容易验证伴随
https://mathoverflow.net/questions/442137

取恒等箭头嵌入与定义域函子。原题提到寻找箭头和核对自然性所需的工作，
这里比较直接验证候选数据时必须涉及的箭头范畴对象。对四种刻画都允许
使用集合范畴中的全部映射。这个比较不涉及任意证明的最短长度。

单位侧仅核对单点集出发的自然性即可，这只涉及恒等箭头之间的方块。
其余三侧各有无穷多个不可省略的对象。即使给定其余所有对象上的正确数据，
并在每个对象上保证余单位的泛性质和 Hom 双射，仍可能在遗漏处出错。
与真实伴随在其余对象上一致，保证了只涉及那些对象的所有方程同时成立。
-/

namespace OMA.S_mo_442137_c2
open CategoryTheory

abbrev D := Arrow (Type)

def F : Type ⥤ D where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk f f (by simp)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev G : D ⥤ Type := Arrow.leftFunc

abbrev UnitData := ∀ X : Type, X ⟶ G.obj (F.obj X)
abbrev CounitData := ∀ Y : D, F.obj (G.obj Y) ⟶ Y
abbrev HomData := ∀ (X : Type) (Y : D), (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y)

def PointChecks (u : UnitData) : Prop :=
  ∀ (X : Type) (x : Unit ⟶ X), x ≫ u X = u Unit ≫ G.map (F.map x)

def UniversalUnit (u : UnitData) : Prop :=
  ∀ (X : Type) (Y : D) (f : X ⟶ G.obj Y),
    ∃! g : F.obj X ⟶ Y, u X ≫ G.map g = f

def UniversalCounit (e : CounitData) : Prop :=
  ∀ (X : Type) (Y : D) (g : F.obj X ⟶ Y),
    ∃! f : X ⟶ G.obj Y, F.map f ≫ e Y = g

def CounitNatural (e : CounitData) : Prop :=
  ∀ (Y Z : D) (g : Y ⟶ Z), F.map (G.map g) ≫ e Z = e Y ≫ g

def HomNaturalLeft (h : HomData) : Prop :=
  ∀ (X X' : Type) (Y : D) (f : X' ⟶ X) (g : F.obj X ⟶ Y),
    h X' Y (F.map f ≫ g) = f ≫ h X Y g

def HomNaturalRight (h : HomData) : Prop :=
  ∀ (X : Type) (Y Z : D) (f : F.obj X ⟶ Y) (g : Y ⟶ Z),
    h X Z (f ≫ g) = h X Y f ≫ G.map g

/-- 在唯一遗漏的对象 T 以外，三种候选数据都与同一个真实伴随一致。
余单位和双射在 T 处也相互对应。左三角恒等式处处成立，右三角在 T 处失败。 -/
def Essential (a : F ⊣ G) (T : D) : Prop :=
  (∀ X, F.obj X ≠ T) ∧
  ∃ (e : CounitData) (h : HomData),
    (∀ Y, Y ≠ T → e Y = a.counit.app Y ∧ ∀ X, h X Y = a.homEquiv X Y) ∧
    UniversalCounit e ∧
    (∀ (X : Type) (Y : D) (f : X ⟶ G.obj Y), (h X Y).symm f = F.map f ≫ e Y) ∧
    HomNaturalLeft h ∧ ¬ HomNaturalRight h ∧ ¬ CounitNatural e ∧
    (∀ X, F.map (a.unit.app X) ≫ e (F.obj X) = 𝟙 (F.obj X)) ∧
    a.unit.app (G.obj T) ≫ G.map (e T) ≠ 𝟙 (G.obj T)

theorem main :
    (∀ u : UnitData, PointChecks u →
      UniversalUnit u ∧ ∃ a : F ⊣ G, ∀ X, a.unit.app X = u X) ∧
    ∃ a : F ⊣ G, PointChecks a.unit.app ∧
      ∀ n : ℕ, ∃ T : D, Nat.card T.right = n + 1 ∧ Essential a T := by sorry

end OMA.S_mo_442137_c2
