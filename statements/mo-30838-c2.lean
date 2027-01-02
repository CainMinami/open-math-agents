-- corrects: mo-30838
import Mathlib

/-!
# 一般 Noetherian 概形的准素分解

原题 https://mathoverflow.net/questions/30838

按题主的定义，准素性要求每个非空开集的截面环都是非零环，且其零因子都是幂零元。
分解的条件直接对有限余积到原概形的态射表述，截面单射性包括非仿射开集。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_30838_c2

def Primary (Y : Scheme.{0}) : Prop :=
  IrreducibleSpace Y ∧ ∀ U : Y.Opens, Nonempty U →
    Nontrivial Γ(Y, U) ∧
      ∀ a b : Γ(Y, U), b ≠ 0 → a * b = 0 → IsNilpotent a

theorem main :
    ∀ (X : Scheme.{0}) [AlgebraicGeometry.IsNoetherian X],
      ∃ (ι : Type) (_ : Finite ι) (Y : ι → Scheme.{0}) (f : ∀ i, Y i ⟶ X),
        (∀ i, IsClosedImmersion (f i) ∧ Primary (Y i)) ∧
        Surjective (Sigma.desc f) ∧
        ∀ U : X.Opens, Function.Injective ((Sigma.desc f).app U) := by
  sorry

end OMA.S_mo_30838_c2
