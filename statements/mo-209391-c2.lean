-- corrects: mo-209391
import Mathlib

/-! MathOverflow 209391. We give structural consequences for every choice
of the homeomorphism onto the proper dense subspace, and examples separating
the two hypotheses. The nth copy is the range of the nth iterate. -/

open Topology Set

namespace OMA.S_mo_209391_c2

def Copy {X : Type} [TopologicalSpace X] (f : X → X) : Prop :=
  IsEmbedding f ∧ DenseRange f ∧ ¬ Function.Surjective f

def Tower {X : Type} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ n : ℕ, IsEmbedding (f^[n]) ∧ DenseRange (f^[n]) ∧
    range (f^[n+1]) ⊂ range (f^[n])

/-- Every point outside each copy has a partner inside it. All pairs of
neighborhoods meet in the copy, infinitely often in the T1 case. -/
def Contact {X : Type} [TopologicalSpace X] (f : X → X) (P : Set X → Prop) : Prop :=
  ∀ n : ℕ, ∀ x ∉ range (f^[n]), ∃ y ∈ range (f^[n]),
    ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, P ((U ∩ V) ∩ range (f^[n]))

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T1Space X] (f : X → X),
      Copy f → Tower f ∧ Contact f Set.Infinite) ∧
    (∀ (X : Type) [TopologicalSpace X] [T1Space X] (f : X → X),
      Copy f → Tower f ∧ ∀ n : ℕ, ∀ x ∉ range (f^[n]),
        ∀ U ∈ 𝓝 x, (U ∩ range (f^[n])).Infinite) ∧
    (T2Space ℚ ∧ ¬ CompactSpace ℚ ∧ ∃ f : ℚ → ℚ, Copy f ∧ range f = {0}ᶜ) ∧
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (f : X → X),
      Copy f → Tower f ∧ Contact f Set.Nonempty) ∧
    (letI : TopologicalSpace ℕ := ⊤
     CompactSpace ℕ ∧ ¬ T1Space ℕ ∧ Copy Nat.succ) := by sorry

end OMA.S_mo_209391_c2
