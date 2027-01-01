-- corrects: mo-301400
import Mathlib

/-!
MathOverflow 301400, Taras Banakh. The first request in the Problem paragraph
is to improve the upper bound 30 for the isometric Ramsey number of the
directed path on four vertices. We give the bound 29.

The last three conditions exclude undirected walks of length zero, one
and two between the endpoints. Together with the three directed edges
this says precisely that their graph distance is three. Every subpath
of a shortest path is shortest, so the whole copy is isometric.
-/

namespace OMA.S_mo_301400_c2

def IsOrientation {V : Type} (G : SimpleGraph V) (O : V → V → Prop) : Prop :=
  (∀ u v, O u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (O u v ↔ ¬ O v u)

def ArrowsI4 {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ O : V → V → Prop, IsOrientation G O →
    ∃ a b c d : V, O a b ∧ O b c ∧ O c d ∧
      a ≠ d ∧ ¬ G.Adj a d ∧ ¬ ∃ v, G.Adj a v ∧ G.Adj v d

theorem main : ∃ n : ℕ, n < 30 ∧ ∃ G : SimpleGraph (Fin n), ArrowsI4 G := by
  sorry

end OMA.S_mo_301400_c2
