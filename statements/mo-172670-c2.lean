-- corrects: mo-172670
import Mathlib

/-!
# 布尔代数的理想格与问题代数的逆重构
https://mathoverflow.net/questions/172670

有补元构成紧致的基。重构时使用这些元素本身，问题对应于它所包含的全部回答。
-/

namespace OMA.S_mo_172670_c2

open Order

/-- 框架分配律、有补元的紧致性和有补元的上确界稠密性。 -/
def QuestionFrame (A : Type) [CompleteLattice A] : Prop :=
  (∀ x : A, ∀ S : Set A, x ⊓ sSup S = ⨆ y ∈ S, x ⊓ y) ∧
  (∀ c : A, IsComplemented c → IsCompactElement c) ∧
  (∀ x : A, sSup {c : A | IsComplemented c ∧ c ≤ x} = x)

/-- 使用所构造的布尔代数自身的序来形成理想，并要求它与原序一致。 -/
def Rebuild (A : Type) [CompleteLattice A] (B : Type) [BooleanAlgebra B]
    (v : B → A) : Prop :=
  (∀ b c : B, b ≤ c ↔ v b ≤ v c) ∧
  ∃ e : A ≃o Ideal B, ∀ x b, b ∈ e x ↔ v b ≤ x

/-- 抽象刻画、由问题重构回答，以及从主理想恢复原布尔代数。 -/
theorem main :
    (∀ (A : Type) [CompleteLattice A], QuestionFrame A ↔
      ∃ (B : Type) (_ : BooleanAlgebra B), Nonempty (A ≃o Ideal B)) ∧
    (∀ (A : Type) [CompleteLattice A], QuestionFrame A →
      ∃ inst : BooleanAlgebra (Complementeds A),
        @Rebuild A _ (Complementeds A) inst Subtype.val) ∧
    (∀ (B : Type) [BooleanAlgebra B],
      ∃ e : B ≃o Complementeds (Ideal B), ∀ b, (e b).val = Ideal.principal b) := by
  sorry

end OMA.S_mo_172670_c2
