-- corrects: opg-cyclic-spanning-subdigraph-with-small-cyclomatic-number
import Mathlib

/-!
Open Problem Garden, Cyclic spanning subdigraph with small cyclomatic number
https://www.openproblemgarden.org/op/cyclic_spanning_subdigraph_with_small_cyclomatic_number

We retain the intended cycle coverage of every vertex as well as every arc.
Nontrivial strong components exclude isolated vertices in the spanning union.
The ambient graph is nonempty to exclude the degenerate empty graph.
-/

namespace OMA.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number_c2

open Classical

variable {V : Type} [Fintype V]

/-- `u` and `v` lie in the same strong component of `D`. -/
def SameStrongComponent (D : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen D.Adj u v ∧ Relation.ReflTransGen D.Adj v u

/-- Every strong component of `D` is nontrivial (has at least two vertices). -/
def AllStrongComponentsNontrivial (D : Digraph V) : Prop :=
  ∀ v : V, ∃ u : V, u ≠ v ∧ SameStrongComponent D v u

/-- `D` is cyclic: every arc lies on a directed cycle. -/
def IsCyclic (D : Digraph V) : Prop :=
  ∀ u v : V, D.Adj u v → Relation.ReflTransGen D.Adj v u

/-- The number of arcs of `D`. -/
noncomputable def numArcs (D : Digraph V) : ℕ :=
  (Finset.univ.filter fun p : V × V => D.Adj p.1 p.2).card

/-- The source uses one global additive constant, even for disconnected graphs. -/
noncomputable def cyclomaticNumber (D : Digraph V) : ℤ :=
  (numArcs D : ℤ) - (Fintype.card V : ℤ) + 1

/-- `S` is a stable set: no arc joins two of its vertices. -/
def IsStable (D : Digraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v

/-- The stability number `α(D)`. -/
noncomputable def stabilityNumber (D : Digraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsStable D S}

/-- **Bondy's conjecture.** A finite loopless digraph all of whose strong components are nontrivial
has a cyclic spanning subdigraph (with nontrivial strong components) of cyclomatic number at most
`α(D)`. -/
theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V), (∀ v : V, ¬ D.Adj v v) →
    AllStrongComponentsNontrivial D →
    ∃ H : Digraph V, (∀ u v : V, H.Adj u v → D.Adj u v) ∧ IsCyclic H ∧
      AllStrongComponentsNontrivial H ∧ cyclomaticNumber H ≤ (stabilityNumber D : ℤ) := by
  sorry

end OMA.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number_c2

