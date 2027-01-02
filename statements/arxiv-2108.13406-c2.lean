-- corrects: arxiv-2108.13406
import Mathlib

/-!
# Regular C5-saturated graphs with few edges

Source: https://arxiv.org/abs/2108.13406 (version 1), Introduction, Question 1.3: "Is it true that
rsat(n, C_5) = o(n^2)?"

**What was wrong.** The statement was the remark that the balanced complete bipartite graph is
regular and saturated for the odd cycles. Nothing was said about the least number of edges.

**What changed.** Question 1.3 is stated.

Notes.
* A graph is C5-saturated if it contains no cycle of length 5 and if the addition of any missing
  edge creates one. rsat(n, C5) is the least number of edges of a regular C5-saturated graph with n
  vertices. The source proves that such graphs exist for all large n.
* rsat(n, C5) = o(n^2) means: for every ε > 0 and every n large enough, there is a regular
  C5-saturated graph with n vertices and at most ε n^2 edges.
* The source asks a question and states no expected answer. The positive form is taken here.
* Known (source): n^2/10 − n is an upper bound for odd n, n^2/4 for even n, and n^{5/4} is a lower
  bound up to a constant. For the triangle the order is n^{3/2}. Without the condition that the
  graph is regular, about 10 n/7 edges are enough.
* A sufficient condition in the source is the existence of small symmetric complete (4,1)-sum-free
  sets in ℤ/n. Its table for n ≤ 140 has sets of at most 10 elements for n ≥ 41.
* This is not the rainbow saturation number, which some papers also write rsat(n, C5).
-/

namespace OMA.S_arxiv_2108_13406_c2

/-- G contains a cycle of length 5. The addition in `Fin 5` is modulo 5. -/
def HasC5 {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : Fin 5 → V, Function.Injective f ∧ ∀ i, G.Adj (f i) (f (i + 1))

/-- G is C5-saturated: it has no cycle of length 5, and each missing edge would create one. -/
def IsC5Saturated {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ HasC5 G ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → HasC5 (G ⊔ SimpleGraph.edge u v)

/-- All the vertices of G have the same number of neighbours. -/
def IsRegular {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ d : ℕ, ∀ v, (G.neighborSet v).ncard = d

/-- **Question 1.3, positive form.** rsat(n, C5) = o(n^2): for every ε > 0 and every large n there
is a regular C5-saturated graph with n vertices and at most ε n^2 edges. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ G : SimpleGraph (Fin n), IsRegular G ∧ IsC5Saturated G ∧
      (G.edgeSet.ncard : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  sorry

end OMA.S_arxiv_2108_13406_c2
