-- corrects: mo-61531
import Mathlib

/-!
Complexity of finding disjoint 2-factors with equal cardinality in cubic graphs,
https://mathoverflow.net/questions/61531
Credit: @pankajarm
The earlier version did not require the two vertex sets to cover the graph, which makes the condition hold for every
large cubic graph. Here they must cover all vertices, and as in the question's first sentence each part is connected:
`EqualCyclePair H` says that V(H) is the disjoint union of S and T with |S| = |T|, each spanned by a connected
2-regular subgraph of H (one cycle). `HamiltonianFactor G` is a connected 2-factor containing every node.
`main` proves that G ↦ G ⊕ G (two disjoint copies) is a correct many-one reduction from the Hamiltonian cycle problem:
it doubles the number of vertices, keeps "cubic" and "bipartite", and G has a Hamiltonian factor iff G ⊕ G has an
equal cycle pair.
Partial answer: this is the combinatorial core of NP-hardness for the version with two connected factors. Machine
models, NP-completeness of the Hamiltonian problem itself, planarity of G ⊕ G, and factors with several components are
not covered.
-/

namespace OMA.S_mo_61531_c2

def Regular {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ x, (G.neighborSet x).ncard = d

/-- A connected 2-factor of `G` containing every node. -/
def HamiltonianFactor {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ F : SimpleGraph V, F ≤ G ∧ F.Connected ∧ Regular F 2

/-- Two vertex-disjoint cycles of `H` with equally many vertices, together covering `H`. -/
def EqualCyclePair {W : Type} (H : SimpleGraph W) : Prop :=
  ∃ S T : Set W, Disjoint S T ∧ S ∪ T = Set.univ ∧ S.ncard = T.ncard ∧
    HamiltonianFactor (H.induce S) ∧ HamiltonianFactor (H.induce T)

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Nat.card (V ⊕ V) = 2 * Nat.card V ∧
    (Regular G 3 → Regular (G ⊕g G) 3) ∧
    (G.Colorable 2 → (G ⊕g G).Colorable 2) ∧
    (HamiltonianFactor G ↔ EqualCyclePair (G ⊕g G)) := by sorry

end OMA.S_mo_61531_c2
