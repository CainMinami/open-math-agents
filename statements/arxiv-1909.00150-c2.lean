-- corrects: arxiv-1909.00150
import Mathlib

/-!
Kwaśny and Przybyło, On inclusion chromatic index of a graph,
https://arxiv.org/abs/1909.00150, original conjecture.

A symmetric function on ordered pairs assigns one colour per undirected edge.
Nonedges are ignored. For each ordered adjacent pair, an incident edge at
the first endpoint must have a colour absent at the second. This excludes
equal palettes too. The palette size is an upper bound, allowing unused colours.

The subcubic theorem (https://doi.org/10.3390/axioms11010033) explicitly
excepts K₂,₃ with one edge subdivided once. That graph needs seven colours.
It is not excluded in the original conjecture, which excludes only C₅.
-/

namespace OMA.S_arxiv_1909_00150_c2

def InclusionColouring {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : V → V → Fin k) : Prop :=
  (∀ u v, c u v = c v u) ∧
  (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c u v ≠ c u w) ∧
  (∀ u v, G.Adj u v → ∃ w, G.Adj u w ∧ ∀ x, G.Adj v x → c u w ≠ c v x)

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 ≤ G.minDegree → IsEmpty (G ≃g SimpleGraph.cycleGraph 5) →
      ∃ c : V → V → Fin ⌈((1 : ℚ) + 1 / ((G.minDegree : ℚ) - 1)) * (G.maxDegree : ℚ)⌉₊,
        InclusionColouring G c := by sorry

end OMA.S_arxiv_1909_00150_c2
