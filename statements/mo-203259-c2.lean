-- corrects: mo-203259
import Mathlib

/-!
MathOverflow 203259. A discrete-time representation for constrained event-driven
adaptive networks, with a rewire-to-same example inspired by Durrett et al.,
Graph fission in an evolving voter model (2012). Proposals can depend on the
entire present configuration. Invalid proposals leave the network unchanged.
Equivalence concerns observable network histories, forgetting proposal identities.
-/
namespace OMA.S_mo_203259_c2
open Classical
noncomputable section

abbrev Net (V A : Type) := SimpleGraph V × (V → A)

variable {X E V A : Type}

def Rows [Fintype E] (w : X → E → ℝ) : Prop :=
  ∀ s, (∀ e, 0 ≤ w s e) ∧ ∑ e, w s e = 1

/-- Marginalize over all proposal histories producing the requested observations. -/
def history [Fintype E] (f : X → E → X) (w : X → E → ℝ) : X → List X → ℝ
  | _, [] => 1
  | s, t :: ts => ∑ e, if f s e = t then w s e * history f w (f s e) ts else 0

def path (K : X → X → ℝ) : X → List X → ℝ
  | _, [] => 1
  | s, t :: ts => K s t * path K t ts

def Chain [Fintype X] (R : X → X → Prop) (K : X → X → ℝ) : Prop :=
  Rows K ∧ ∀ s t, K s t ≠ 0 → R s t

/-- Both directions preserve all finite path laws from each deterministic start. -/
def Represents [Fintype X] [Fintype E] (f : X → E → X) (R : X → X → Prop) : Prop :=
  (∀ w, Rows w → ∃! K, Chain R K ∧ history f w = path K) ∧
  (∀ K, Chain R K → ∃ w, Rows w ∧ history f w = path K)

abbrev Proposal (V : Type) := Option (V × V × Option V)

def discord (s : Net V A) (i j : V) : Prop := s.1.Adj i j ∧ s.2 i ≠ s.2 j

def target (s : Net V A) (i k : V) : Prop :=
  i ≠ k ∧ ¬ s.1.Adj i k ∧ s.2 i = s.2 k

def copyOpinion (s : Net V A) (i j : V) : Net V A :=
  (s.1, Function.update s.2 i (s.2 j))

def rewire (s : Net V A) (i j k : V) : Net V A :=
  ((s.1 \ SimpleGraph.edge i j) ⊔ SimpleGraph.edge i k, s.2)

def voter (s : Net V A) : Proposal V → Net V A
  | none => s
  | some (i,j,none) => if discord s i j then copyOpinion s i j else s
  | some (i,j,some k) =>
    if discord s i j ∧ target s i k then rewire s i j k else s

def Legal (s t : Net V A) : Prop :=
  t = s ∨ ∃ i j, discord s i j ∧
    (t = copyOpinion s i j ∨ ∃ k, target s i k ∧ t = rewire s i j k)

theorem main : ∀ (V A : Type) [Fintype V] [Fintype A],
    Represents (voter (V := V) (A := A)) Legal ∧
    ∀ (E : Type) [Fintype E] [Nonempty E] (f : Net V A → E → Net V A),
      Represents f (fun s t => ∃ e, f s e = t) := by sorry

end
end OMA.S_mo_203259_c2
