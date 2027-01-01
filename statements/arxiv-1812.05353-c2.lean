-- corrects: arxiv-1812.05353
import Mathlib

/-!
# Is there a strongly regular graph with parameters (3250, 57, 0, 1)?

Source: Kristína Kováčiková, *Induced Subgraphs in Strongly Regular Graphs*,
https://arxiv.org/abs/1812.05353v1, abstract and introduction.

Quote (abstract): "srg(3250, 57, 0, 1) (existence of which is a famous open problem)".

**What was wrong.** The previous version stated Proposition 6.1, the standard fact that a graph of
rank three is strongly regular. The thesis proves it, and it does not concern the open problem.

**What changed.** `main` states the existence of the graph with these parameters, the missing Moore
graph of degree 57 and diameter two. The source does not say which answer it expects. This is the
positive form; a disproof answers the question too.

Notes.
* `IsSRGWith 3250 57 0 1`: 3250 vertices, every degree is 57, adjacent vertices have no common
  neighbour, and distinct nonadjacent vertices have exactly one.
* Every graph with 3250 vertices is isomorphic to one on `Fin 3250`, so the vertex set is no
  restriction.
-/

namespace OMA.S_arxiv_1812_05353_c2

/-- Existence of a strongly regular graph with parameters `(3250, 57, 0, 1)`. -/
theorem main :
    ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj), G.IsSRGWith 3250 57 0 1 := by
  sorry

end OMA.S_arxiv_1812_05353_c2
