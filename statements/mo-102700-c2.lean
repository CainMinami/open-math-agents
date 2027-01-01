-- corrects: mo-102700
import Mathlib

/-!
Does local strict contractibility imply ANR?, https://mathoverflow.net/questions/102700
Credit: @pankajarm
Background result: the implications known in the easy direction, for a compact metric space X.
`main` proves ANR => locally equiconnected => locally strictly contractible. Here ANR means that
every embedded copy of X in a metric space is a retract of an open neighbourhood; locally
equiconnected (the notion Sergey Melikhov's comments point to) means that one homotopy, defined on
a neighbourhood of the diagonal, moves x to y and is constant on the diagonal; locally strictly
contractible is the notion of the question, with the contraction defined on V and fixing p.
The composite, ANR => locally strictly contractible, is stated without proof in the question. The converse asked for is not covered; by the same comments, whether locally
equiconnected compacta are ANRs is a long-standing open problem.
-/

namespace OMA.S_mo_102700_c2

/-- Every copy of `X` embedded in a metric space is a retract of an open neighbourhood. -/
def IsANR (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (i : X → Y), Topology.IsEmbedding i →
    ∃ U : Set Y, IsOpen U ∧ Set.range i ⊆ U ∧
      ∃ r : Y → X, ContinuousOn r U ∧ ∀ x, r (i x) = x

/-- Nearby points are joined by paths depending continuously on them, constant on the diagonal. -/
def LocallyEquiconnected (X : Type) [TopologicalSpace X] : Prop :=
  ∃ W : Set (X × X), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧
    ∃ H : W × unitInterval → X, Continuous H ∧
      (∀ w, H (w, 0) = w.1.1) ∧ (∀ w, H (w, 1) = w.1.2) ∧
      ∀ (w : W) (t : unitInterval), w.1.1 = w.1.2 → H (w, t) = w.1.1

/-- Each neighbourhood `U` of `p` contains a neighbourhood `V` of `p` that contracts to `p`
inside `U` by a homotopy leaving `p` fixed. -/
def LocallyStrictlyContractible (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (p : X) (U : Set X), IsOpen U → p ∈ U →
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ H : V × unitInterval → X, Continuous H ∧
        (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) = p) ∧ (∀ x t, H (x, t) ∈ U) ∧
        ∀ (x : V) (t : unitInterval), (x : X) = p → H (x, t) = p

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X],
    (IsANR X → LocallyEquiconnected X) ∧
    (LocallyEquiconnected X → LocallyStrictlyContractible X) := by sorry

end OMA.S_mo_102700_c2
