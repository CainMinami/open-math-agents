-- corrects: mo-333346
import Mathlib

/-!
MathOverflow 333346. 用基变换后单个环元素的粘合刻画覆盖。
仿射直线上的具体覆盖说明不存在类似 Zariski 拓扑的有限覆盖基。
-/

namespace OMA.S_mo_333346_c2
open CategoryTheory

abbrev fp : ObjectProperty (CommAlgCat.{0} ℂ) := fun A => Algebra.FinitePresentation ℂ A
abbrev Site := fp.FullSubcategoryᵒᵖ
abbrev Coord (X : Site) := X.unop.obj.carrier
abbrev res {X Y : Site} (f : Y ⟶ X) : Coord X →ₐ[ℂ] Coord Y := f.unop.hom.hom

def Admissible (K : GrothendieckTopology Site) : Prop :=
  K.Subcanonical ∧ ∀ L : Site, IsLocalRing (Coord L) → ∀ S : Sieve L, S ∈ K L → S = ⊤

def Glues {X : Site} (S : Sieve X) : Prop :=
  ∀ x : ∀ ⦃Y : Site⦄ (f : Y ⟶ X), S f → Coord Y,
    (∀ ⦃Y Z W : Site⦄ (g : W ⟶ Y) (h : W ⟶ Z) ⦃u : Y ⟶ X⦄ ⦃v : Z ⟶ X⦄
      (hu : S u) (hv : S v), g ≫ u = h ≫ v → res g (x u hu) = res h (x v hv)) →
    ∃! a : Coord X, ∀ ⦃Y : Site⦄ (f : Y ⟶ X) (hf : S f), res f a = x f hf

noncomputable abbrev line : Site := Opposite.op (⟨CommAlgCat.of ℂ (Polynomial ℂ),
  Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType ℂ (Polynomial ℂ))⟩ :
    fp.FullSubcategory)

theorem main : ∃ J : GrothendieckTopology Site,
    IsGreatest {K | Admissible K} J ∧
    (∀ (X : Site) (S : Sieve X), S ∈ J X ↔
      (∀ (Y : Site) (f : Y ⟶ X), Glues (S.pullback f)) ∧
      (∀ (L : Site), IsLocalRing (Coord L) → ∀ f : L ⟶ X, S f)) ∧
    ∃ S : Sieve line, S ∈ J line ∧
      (∀ (Y : Site) (f : Y ⟶ line), S f ↔
        IsSquare (res f Polynomial.X) ∨ IsUnit (res f Polynomial.X) ∨
          IsNilpotent (res f Polynomial.X)) ∧
      ∀ (n : ℕ) (Y : Fin n → Site) (f : ∀ i, Y i ⟶ line),
        (∀ i, S (f i)) → Sieve.ofArrows Y f ∉ J line := by sorry

end OMA.S_mo_333346_c2
