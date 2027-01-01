-- corrects: mo-58649
import Mathlib

/-! MathOverflow 58649, question (1). All three substructures are algebraically
closed in the ambient model. The amalgam must itself be a model of the theory.
No finite generation or countability condition is imposed on the substructures. -/
namespace OMA.S_mo_58649_c2
open FirstOrder Cardinal

def ClosedOver {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M]
    (A : L.Substructure M) : Prop :=
  ∀ s : Set M, (A : Set M).Definable₁ L s → s.Finite → s ⊆ (A : Set M)

theorem main : ∀ (L : FirstOrder.Language.{0,0}) (T : L.Theory), (ℵ₀ : Cardinal.{0}).Categorical T →
    ∀ (M : Type) [L.Structure M] [Nonempty M] [M ⊨ T]
      (A B C : L.Substructure M) (hB : A ≤ B) (hC : A ≤ C),
      ClosedOver A → ClosedOver B → ClosedOver C →
      ∃ (N : Type) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T)
        (f : L.Embedding B N) (g : L.Embedding C N),
        (∀ x : A, f (A.inclusion hB x) = g (A.inclusion hC x)) ∧
        Set.range f ∩ Set.range g = Set.range (fun x : A => f (A.inclusion hB x)) := by sorry

end OMA.S_mo_58649_c2
