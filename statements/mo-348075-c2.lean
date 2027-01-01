-- corrects: mo-348075
import Mathlib

/-!
对于给定的 étale 局部分裂，份数 d 就是该邻域上的次数。
选定几何基点在邻域中的提升后，每一份给出一个几何纤维元素。
若邻域本身有限，群元素在固定提升下置换各份，等价于保持份的编号而移动提升。
普通纤维只记录它在 Y 中的像点。最后一项刻画作用何时能下降到这些像点。
-/
namespace OMA.S_mo_348075_c2
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

def finiteEtale (X : Scheme.{0}) : ObjectProperty (Over X) :=
  fun Y => IsFinite Y.hom ∧ Etale Y.hom

abbrev FinEt (X : Scheme.{0}) := (finiteEtale X).FullSubcategory

variable {X : Scheme.{0}} {K : Type} [Field K]
  (x : Spec (CommRingCat.of K) ⟶ X)

noncomputable def fiber : FinEt X ⥤ Type where
  obj Y := { y : Spec (CommRingCat.of K) ⟶ Y.obj.left // y ≫ Y.obj.hom = x }
  map f := TypeCat.ofHom fun y => ⟨y.val ≫ f.hom.left, by rw [Category.assoc, Over.w, y.property]⟩
  map_id Y := by apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext; exact Category.comp_id _
  map_comp f g := by apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext; exact (Category.assoc _ _ _).symm

abbrev PiOne := Aut (fiber x)

structure Chart (Y : FinEt X) (d : ℕ) where
  U : Scheme.{0}
  p : U ⟶ X
  etale : Etale p
  u : Spec (CommRingCat.of K) ⟶ U
  liesOver : u ≫ p = x
  sheet : Fin d → (U ⟶ pullback p Y.obj.hom)
  section_fst : ∀ i, sheet i ≫ pullback.fst p Y.obj.hom = 𝟙 U
  immersion : ∀ i, IsOpenImmersion (sheet i)
  cover : ∀ z : ↥(pullback p Y.obj.hom), ∃ i, z ∈ Set.range (sheet i)
  disjoint : ∀ i j z, z ∈ Set.range (sheet i) → z ∈ Set.range (sheet j) → i = j

variable {x} {Y : FinEt X} {d : ℕ}

def Chart.asCover (c : Chart x Y d) (h : IsFinite c.p) : FinEt X :=
  ⟨Over.mk c.p, h, c.etale⟩

def Chart.baseLift (c : Chart x Y d) (h : IsFinite c.p) : (fiber x).obj (c.asCover h) :=
  ⟨c.u, c.liesOver⟩

noncomputable def label (c : Chart x Y d) (i : Fin d) : (fiber x).obj Y :=
  ⟨c.u ≫ c.sheet i ≫ pullback.snd c.p Y.obj.hom, by
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc (c.sheet i),
      c.section_fst, Category.id_comp, c.liesOver]⟩

abbrev Ordinary (x : Spec (CommRingCat.of K) ⟶ X) (Y : FinEt X) :=
  { z : Y.obj.left // Y.obj.hom z = x default }

noncomputable def point (y : (fiber x).obj Y) : Ordinary x Y :=
  ⟨y.val default, by rw [← Scheme.Hom.comp_apply, y.property]⟩

theorem main : ∀ (X : Scheme.{0}) (K : Type) [Field K] [IsAlgClosed K]
    (x : Spec (CommRingCat.of K) ⟶ X) (Y : FinEt X) (d : ℕ) (c : Chart x Y d),
    Function.Bijective (label c) ∧
    ∃ ρ : PiOne x →* Equiv.Perm (Fin d),
      (∀ g i, label c (ρ g i) = g.hom.app Y (label c i)) ∧
      (∀ (h : IsFinite c.p) (g : PiOne x) (i : Fin d),
        (label c (ρ g i)).val =
          (g.hom.app (c.asCover h) (c.baseLift h)).val ≫ c.sheet i ≫ pullback.snd c.p Y.obj.hom) ∧
      (∀ (d' : ℕ) (b : Chart x Y d'), ∃ t : Fin d ≃ Fin d',
        (∀ i, label b (t i) = label c i) ∧
        ∀ g i, label b (t (ρ g i)) = g.hom.app Y (label b (t i))) ∧
      ((∃ σ : PiOne x →* Equiv.Perm (Ordinary x Y),
          ∀ g i, σ g (point (label c i)) = point (label c (ρ g i))) ↔
        ∀ g i j, point (label c i) = point (label c j) →
          point (label c (ρ g i)) = point (label c (ρ g j))) := by sorry

end OMA.S_mo_348075_c2
