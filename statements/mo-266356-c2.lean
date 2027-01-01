-- corrects: mo-266356
import Mathlib

namespace OMA.S_mo_266356_c2

/-!
MathOverflow 266356 asks for other properties characterized by 2-factors.
We give a criterion for a perfect matching cut. Contracting each cycle of
the spanning 2-factor, keeping all loops from chords, must leave no
odd closed walk. We express this before contraction by counting only
steps outside the factor, with multiplicity.
-/

variable {V : Type}

/-- The edges between the two shores form a perfect matching. -/
def HasPerfectMatchingCut (G : SimpleGraph V) : Prop :=
  ∃ side : V → Bool, ∀ v, ∃! w, G.Adj v w ∧ side v ≠ side w

/-- A spanning subgraph of degree two at every vertex. -/
def IsTwoFactor (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ v, (F.neighborSet v).ncard = 2

open Classical in
noncomputable def outsideSteps {G : SimpleGraph V} (F : SimpleGraph V) :
    {u v : V} → G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => (if F.Adj u w then 0 else 1) + outsideSteps F p

theorem main : ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 3) →
    (HasPerfectMatchingCut G ↔
      ∃ F : SimpleGraph V, IsTwoFactor G F ∧
        ∀ v (p : G.Walk v v), Even (outsideSteps F p)) := by sorry

end OMA.S_mo_266356_c2
