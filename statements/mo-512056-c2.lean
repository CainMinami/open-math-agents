-- corrects: mo-512056
import Mathlib

/-!
MathOverflow 512056 征集图 minor 定理在其他范畴中的类比。
这里采用原帖的 epi、mono 版本。阿贝尔范畴中的 minor 就是子商。
先给出有限禁子商刻画和按有限直和分解的判据，再对主理想整环
上的有限生成模范畴给出完整判定，允许自由部分及任意多的挠因子。
-/

namespace OMA.S_mo_512056_c2

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

def minor {C : Type 1} [Category.{0} C] (A B : C) : Prop :=
  ∃ (D : C) (q : D ⟶ A) (i : D ⟶ B), Epi q ∧ Mono i

def finiteObstructions (C : Type 1) [Category.{0} C] : Prop :=
  ∀ S : Set C, (∀ ⦃A B⦄, minor A B → B ∈ S → A ∈ S) →
    ∃ F : Set C, F.Finite ∧ ∀ B : C, B ∈ S ↔ ∀ A ∈ F, ¬ minor A B

noncomputable def directSum {C : Type 1} [Category.{0} C] [Abelian C] (L : List C) : C :=
  L.foldr (fun X Y => X ⊞ Y) 0

theorem main :
    (∀ (C : Type 1) [Category.{0} C] [Abelian C],
      IsPreorder C minor ∧
      (WellQuasiOrdered (minor (C := C)) ↔ finiteObstructions C) ∧
      (∀ S : Set C, (∀ X : C, ∃ L : List C, (∀ Y ∈ L, Y ∈ S) ∧ Nonempty (X ≅ directSum L)) →
        (WellQuasiOrdered (minor (C := C)) ↔ S.PartiallyWellOrderedOn minor))) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R],
      WellQuasiOrdered (minor (C := FGModuleCat.{0} R)) ↔
        {I : Ideal R | I.IsMaximal}.Finite) := by sorry

end OMA.S_mo_512056_c2
