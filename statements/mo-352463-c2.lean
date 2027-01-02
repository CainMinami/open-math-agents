-- corrects: mo-352463
import Mathlib

/-!
# The octahedral question for groups
https://mathoverflow.net/questions/352463

这里取八面体公理的右正合部分。给定 f、g 和复合的三个余核，
构造第四个余核对，并使相关三角形交换。无需假设加性或给定平移函子。
第二条规律从四个余核构造唯一的比较同构，补全原作者在评论中提出的
两个正规子群的 3 × 3 图的右下角。

在群范畴中，先商掉 X 后，Y 的剩余映射是 Y 到 Z/X 的复合。
若 X ≤ Y，反过来先商掉 Y 后，X 的剩余映射为零，故可用恒等态射
作为其余核，得到第三同构定理。若交平凡，则两个剩余映射均为单态射。
-/

namespace OMA.S_mo_352463_c2

open CategoryTheory CategoryTheory.Limits

/-- 指定商映射的余核泛性质。 -/
def QuotientPair {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]
    {A B D : C} (f : A ⟶ B) (q : B ⟶ D) : Prop :=
  f ≫ q = 0 ∧ ∀ (T : C) (t : B ⟶ T), f ≫ t = 0 → ∃! u : D ⟶ T, q ≫ u = t

def Octahedron (C : Type 1) [Category.{0} C] [HasZeroMorphisms C] : Prop :=
  ∀ {A B D F G H : C} (f : A ⟶ B) (g : B ⟶ D)
    (p : B ⟶ F) (q : D ⟶ G) (r : D ⟶ H),
    QuotientPair f p → QuotientPair g q → QuotientPair (f ≫ g) r →
    ∃ (u : F ⟶ H) (v : H ⟶ G), p ≫ u = g ≫ r ∧ r ≫ v = q ∧ QuotientPair u v

def Interchange (C : Type 1) [Category.{0} C] [HasZeroMorphisms C] : Prop :=
  ∀ {X Y Z A B D E : C} (x : X ⟶ Z) (y : Y ⟶ Z)
    (p : Z ⟶ A) (q : Z ⟶ B) (r : A ⟶ D) (s : B ⟶ E),
    QuotientPair x p → QuotientPair y q → QuotientPair (y ≫ p) r →
    QuotientPair (x ≫ q) s → ∃! e : D ≅ E, (p ≫ r) ≫ e.hom = q ≫ s

abbrev proj {Z : Type} [Group Z] (X : Subgroup Z) [X.Normal] :
    GrpCat.of Z ⟶ GrpCat.of (Z ⧸ X) :=
  GrpCat.ofHom (QuotientGroup.mk' X)

abbrev inc {Z : Type} [Group Z] (X : Subgroup Z) : GrpCat.of X ⟶ GrpCat.of Z :=
  GrpCat.ofHom X.subtype

abbrev residual {Z : Type} [Group Z] (X Y : Subgroup Z) [X.Normal] [Y.Normal] :=
  proj (Y.map (QuotientGroup.mk' X))

instance groupZeros : HasZeroMorphisms GrpCat.{0} where
  zero X Y := ⟨GrpCat.ofHom (1 : X →* Y)⟩
  comp_zero := by intros; rfl
  zero_comp := by intro X Y Z f; apply GrpCat.ext; intro x; exact f.hom.map_one

theorem main :
    (∀ (C : Type 1) [Category.{0} C] [HasZeroMorphisms C],
      Octahedron C ∧ Interchange C) ∧
    ∀ (Z : Type) [Group Z] (X Y : Subgroup Z) [X.Normal] [Y.Normal],
      QuotientPair (inc X) (proj X) ∧
      QuotientPair (inc Y ≫ proj X) (residual X Y) ∧
      (∃! e : GrpCat.of ((Z ⧸ X) ⧸ Y.map (QuotientGroup.mk' X)) ≅
          GrpCat.of ((Z ⧸ Y) ⧸ X.map (QuotientGroup.mk' Y)),
        (proj X ≫ residual X Y) ≫ e.hom = proj Y ≫ residual Y X) ∧
      (X ≤ Y → ∃! e : GrpCat.of ((Z ⧸ X) ⧸ Y.map (QuotientGroup.mk' X)) ≅
          GrpCat.of (Z ⧸ Y), (proj X ≫ residual X Y) ≫ e.hom = proj Y) ∧
      (X ⊓ Y = ⊥ → Mono (inc Y ≫ proj X) ∧ Mono (inc X ≫ proj Y)) := by
  sorry

end OMA.S_mo_352463_c2
