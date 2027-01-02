-- corrects: mo-316923
import Mathlib

/-!
Serre《Galois Cohomology》I §3.5 的极小对构造。
https://mathoverflow.net/questions/316923

由 Yoneda 引理，箭头 Hom(-, A) ⟶ P 就是元素 x ∈ P(A)。
对之间的态射 u 满足 P(u)(x') = x。极小性指 x 无法从真商拉回。
取全部极小对，允许同构的不同代表，故得到薄范畴形式的预序。
-/

namespace OMA.S_mo_316923_c2

open CategoryTheory CategoryTheory.Limits

noncomputable section
variable {C : Type} [SmallCategory C]

abbrev Pairs (P : Cᵒᵖ ⥤ Type) := CostructuredArrow yoneda P

def minimalPair (P : Cᵒᵖ ⥤ Type) : ObjectProperty (Pairs P) :=
  fun A => ∀ (B : Pairs P) (f : A ⟶ B), Epi f.left → IsIso f.left

abbrev stages (P : Cᵒᵖ ⥤ Type) :=
  (minimalPair P).ι ⋙ CostructuredArrow.proj yoneda P

/-- 每个对都降到极小商。极小对构成有向系统，过渡映射是单态。
其典范余锥给出原函子，在 Ind C 中取同一系统的直极限即得表示对象。 -/
def SerreConstruction [Abelian C] (T : Cᵒᵖ ⥤ AddCommGrpCat.{0}) : Prop :=
  let P := T ⋙ forget AddCommGrpCat
  (∀ A : Pairs P, ∃ (B : Pairs P) (f : A ⟶ B), Epi f.left ∧ minimalPair P B) ∧
  (∀ A B : Pairs P, minimalPair P B → Subsingleton (A ⟶ B)) ∧
  (∀ A B : Pairs P, minimalPair P A → ∀ f : A ⟶ B, Mono f.left) ∧
  IsFiltered (minimalPair P).FullSubcategory ∧
  Nonempty (IsColimit ((Presheaf.tautologicalCocone P).whisker (minimalPair P).ι)) ∧
  ∃ c : Cocone (stages P ⋙ Ind.yoneda), Nonempty (IsColimit c) ∧
    Nonempty (Ind.yoneda.op ⋙ preadditiveYoneda.obj c.pt ≅ T)

/-- 固定群及次数，取连续上同调及其系数诱导映射。 -/
def cohomology (G : ProfiniteGrp.{0}) (n : ℕ) :
    TopRep.{0} ℤ G ⥤ TopModuleCat.{0} ℤ where
  obj X := continuousCohomology n X
  map {X _Y} f := ContinuousCohomology.map (ContinuousMonoidHom.id G) (X := X) f n
  map_id X := ContinuousCohomology.map_id X n
  map_comp {X Y Z} f g :=
    ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G)
      (X := X) (Y := Y) (Z := Z) f g n

abbrev cohomologyGroups {G : ProfiniteGrp.{0}} (M : C ⥤ TopRep.{0} ℤ G) (n : ℕ) :=
  M ⋙ cohomology G n ⋙ forget₂ (TopModuleCat ℤ) (ModuleCat ℤ) ⋙
    forget₂ (ModuleCat ℤ) AddCommGrpCat

/-- 在系数范畴上考虑 A ↦ Hom(Hⁿ(G, M(A)), ℚ/ℤ)。 -/
abbrev dualCohomology {G : ProfiniteGrp.{0}} (M : C ⥤ TopRep.{0} ℤ G) (n : ℕ) :=
  (cohomologyGroups M n).op ⋙ preadditiveYoneda.obj (AddCommGrpCat.of (AddCircle (1 : ℚ)))

/-- 原帖的反变正合性表示在对偶范畴上左正合。应用中直接以该次数的
连续上同调右正合为前提，系数可由任意实现函子 M 给出。 -/
theorem main : ∀ (C : Type) [SmallCategory C] [Abelian C] [∀ X : C, IsNoetherianObject X],
    (∀ (T : Cᵒᵖ ⥤ AddCommGrpCat.{0}) [T.Additive] [PreservesFiniteLimits T],
      SerreConstruction T) ∧
    (∀ (G : ProfiniteGrp.{0}) (M : C ⥤ TopRep.{0} ℤ G) (n : ℕ)
      [PreservesFiniteColimits (cohomologyGroups M n)],
      SerreConstruction (dualCohomology M n)) := by sorry

end
end OMA.S_mo_316923_c2
