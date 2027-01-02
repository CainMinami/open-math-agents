import Mathlib

/-!
# Rich-neighbour edge-colourings of subcubic multigraphs with five colours

Source: https://arxiv.org/html/2611.24297v1#Thmtheorem1
Credit: @marcellantal

Conjecture (Petruševski and Škrekovski): every finite connected loopless multigraph of maximum
degree at most 3, other than K₄, has a rich-neighbour 5-colouring.

A multigraph has a vertex type `V`, an edge type `E` and a map `ends : E → Sym2 V` giving the
unordered pair of ends of each edge. Parallel edges are different elements of `E` with the same
value of `ends`, so they count separately in degrees and are adjacent to each other.
The problem asks for a proof for all such graphs or for a counterexample; the positive form is stated.
-/

namespace OMA.S_rich_neighbour_five_edge_colouring_subcubic

variable {V E : Type}

/-- Two different edges that share at least one end. -/
def Adjacent (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f

/-- The graph is nonempty and any two vertices are joined by a walk. -/
def IsConnected (ends : E → Sym2 V) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen (fun x y => ∃ e : E, ends e = s(x, y)) u v

/-- For a loopless multigraph: four vertices, each pair joined by exactly one edge. -/
def IsK4 (ends : E → Sym2 V) : Prop :=
  Nat.card V = 4 ∧ ∀ u v : V, u ≠ v → ∃! e : E, ends e = s(u, v)

/-- An edge is rich if the other edges sharing an end with it have pairwise distinct colours. -/
def IsRich {k : ℕ} (ends : E → Sym2 V) (c : E → Fin k) (e : E) : Prop :=
  ∀ f g : E, Adjacent ends e f → Adjacent ends e g → c f = c g → f = g

/-- A proper edge-colouring in which every edge adjacent to some edge is adjacent to a rich edge. -/
def IsRichNeighbourColouring {k : ℕ} (ends : E → Sym2 V) (c : E → Fin k) : Prop :=
  (∀ e f : E, Adjacent ends e f → c e ≠ c f) ∧
  ∀ e : E, (∃ f : E, Adjacent ends e f) → ∃ f : E, Adjacent ends e f ∧ IsRich ends c f

theorem main : ∀ (V E : Type) [Finite V] [Finite E] (ends : E → Sym2 V),
    (∀ e : E, ¬ (ends e).IsDiag) →
    IsConnected ends →
    (∀ v : V, Nat.card {e : E // v ∈ ends e} ≤ 3) →
    ¬ IsK4 ends →
    ∃ c : E → Fin 5, IsRichNeighbourColouring ends c := by
  sorry

end OMA.S_rich_neighbour_five_edge_colouring_subcubic
