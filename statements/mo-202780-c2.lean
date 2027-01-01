-- corrects: mo-202780
import Mathlib

/-!
# Topological systems of imprimitivity

https://mathoverflow.net/questions/202780 asks for results about these actions.
We give a general characterization by generation in the abstract acting group,
and the open intermediate subgroup criterion for the homogeneous spaces in the
last paragraph of the question. The first result applies in particular to
totally disconnected spaces, without minimality or compactness. The second
works for all topological groups and subgroups, including totally disconnected
groups with closed subgroups.

As usual blocks are nonempty (allowing an empty block would make the family
consisting of the empty set and the whole space an obstruction). We test for
two distinct blocks and at least one block with two distinct points.
-/

namespace OMA.S_mo_202780_c2

open scoped Pointwise

def IsSystem (G : Type) {X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    (P : Set (Set X)) : Prop :=
  (∀ U ∈ P, IsOpen U ∧ U.Nonempty) ∧ P.PairwiseDisjoint id ∧
  (∀ g : G, ∀ U ∈ P, g • U ∈ P) ∧ Dense (⋃₀ P)

def TopPrimitive (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ P : Set (Set X), IsSystem G P → ¬ (P.Nontrivial ∧ ∃ U ∈ P, U.Nontrivial)

def returns (G : Type) {X : Type} [Group G] [MulAction G X] (U : Set X) : Set G :=
  {g | ∃ x ∈ U, g • x ∈ U}

theorem main :
    (∀ (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
      [ContinuousConstSMul G X], TopPrimitive G X ↔
        ∀ U : Set X, IsOpen U → U.Nontrivial →
          Dense ((Set.univ : Set G) • U) ∧ Subgroup.closure (returns G U) = ⊤) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (H : Subgroup G), TopPrimitive G (G ⧸ H) ↔
        ¬ ∃ K : Subgroup G, H < K ∧ K < ⊤ ∧ IsOpen (K : Set G)) := by
  sorry

end OMA.S_mo_202780_c2
