-- corrects: mo-356675-c2
import Mathlib

/-!
Is each zero-dimensional cometrizable space zero-cometrizable?

Source: https://mathoverflow.net/questions/356675 (Taras Banakh, CC BY-SA 4.0).

The source defines a topological space `X` to be:
* cometrizable if `X` admits a weaker (coarser) metrizable topology `τ` such that for every
  point `x ∈ X` and every neighbourhood `U` of `x` there exists a neighbourhood `V ⊆ U` of `x`
  whose `τ`-closure is contained in `U`;
* zero-cometrizable if `X` admits a weaker (coarser) metrizable topology `τ` such that `X` has
  a base of open subsets that are `τ`-closed;
and asks: Is each zero-dimensional cometrizable space (with a countable network)
zero-cometrizable?

How `mo-356675-c3` fixes earlier editions:
* `mo-356675` stated only the general question without the countable-network variant, and its
  definitions of `Cometrizable` and `ZeroCometrizable` allowed the local variable `τ` to shadow
  the original topology `t` in `nhds`, `IsTopologicalBasis`, and `IsOpen`.
* `mo-356675-c2` fixed those definitions to refer explicitly to `t` and stated only the
  countable-network variant (restricted to `Type`), omitting the general question.
* `mo-356675-c3` states the complete answer to both questions from the source in full universe
  generality (`Type u`): the general implication is false, while the countable-network
  implication is true.

Conventions:
* In Lean's order on `TopologicalSpace X`, `t ≤ τ` means `τ` is coarser (weaker) than `t`.
* A network refines every open neighbourhood at its point; its members need not be open.
* Zero-dimensional means that the clopen sets form a base of the topology.

Attribution: the countable-network definitions and positive part build on `mo-356675-c2`;
the general counterexample part builds on `mo-356675`.
-/

namespace OMA.S_mo_356675_c3

universe u

/-- `X` has a countable network: a countable family of subsets refining every open
neighbourhood at each of its points. -/
def HasCountableNetwork (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ N : Set (Set X), N.Countable ∧
    ∀ U : Set X, @IsOpen X t U → ∀ x ∈ U, ∃ s ∈ N, x ∈ s ∧ s ⊆ U

/-- Zero-dimensional: the clopen sets form a base of the topology. -/
def ZeroDimensional (X : Type u) [t : TopologicalSpace X] : Prop :=
  @TopologicalSpace.IsTopologicalBasis X t {s : Set X | @IsClopen X t s}

/-- Cometrizable: `X` admits a weaker metrizable topology `τ` such that every `t`-neighbourhood
contains a `t`-neighbourhood whose `τ`-closure lies inside it. -/
def Cometrizable (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ τ : TopologicalSpace X, t ≤ τ ∧ @TopologicalSpace.MetrizableSpace X τ ∧
    ∀ x : X, ∀ U ∈ @nhds X t x, ∃ V ∈ @nhds X t x, V ⊆ U ∧ @closure X τ V ⊆ U

/-- Zero-cometrizable: `X` admits a weaker metrizable topology `τ` such that `X` has a base
of `t`-open, `τ`-closed sets. -/
def ZeroCometrizable (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ τ : TopologicalSpace X, t ≤ τ ∧ @TopologicalSpace.MetrizableSpace X τ ∧
    ∃ B : Set (Set X), @TopologicalSpace.IsTopologicalBasis X t B ∧
      ∀ s ∈ B, @IsOpen X t s ∧ @IsClosed X τ s

theorem main :
    (¬ ∀ (X : Type u) [TopologicalSpace X],
      ZeroDimensional X → Cometrizable X → ZeroCometrizable X) ∧
    (∀ (X : Type u) [TopologicalSpace X],
      HasCountableNetwork X → ZeroDimensional X → Cometrizable X → ZeroCometrizable X) := by
  sorry

end OMA.S_mo_356675_c3
