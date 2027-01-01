-- corrects: mo-92517
import Mathlib

/-!
MathOverflow 92517, xor2k. Is there a graph-theoretic restriction on the
non-isolated part of the non-separation graph of the Wallman compactification
of a Hausdorff non-normal space?

We give one such restriction and exhibit its failure on an isolate-free graph.
Closed graph neighbourhoods (a vertex together with its neighbours) have the
finite intersection property implication below. This follows from compactness
alone, so the proof also works without the separation assumptions on the base.
The excluded graph is the countably infinite complete graph minus a perfect
matching, with the two vertices of each pair indexed by the same natural number.
-/

namespace OMA.S_mo_92517_c2

variable (X : Type) [TopologicalSpace X]

/-- Nonempty closed sets, stable under binary intersections. Maximality among
these families gives the usual closed ultrafilters (upward closure is automatic). -/
def centeredClosed (F : Set (Set X)) : Prop :=
  Set.univ ∈ F ∧
  (∀ A ∈ F, IsClosed A ∧ A.Nonempty) ∧
  ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F

/-- The points of the Wallman compactification. -/
def Wallman := {F : Set (Set X) // Maximal (centeredClosed X) F}

/-- The closed subbasis consists of the sets of filters containing a given closed set. -/
instance wallmanTopology : TopologicalSpace (Wallman X) :=
  TopologicalSpace.generateFrom {U | ∃ A : Set X, IsClosed A ∧
    U = {p : Wallman X | A ∉ p.val}}

def nonSepGraph (Y : Type) [TopologicalSpace Y] : SimpleGraph Y where
  Adj x y := x ≠ y ∧ ¬ SeparatedNhds ({x} : Set Y) {y}
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hs => h.2 hs.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Restrict to the induced graph on vertices incident to an edge. -/
def coreGraph {V : Type} (G : SimpleGraph V) :=
  G.induce {v | ∃ w, G.Adj v w}

/-- Any nonempty collection of closed neighbourhoods with nonempty
finite intersections has nonempty total intersection. -/
def commonNeighborProperty {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty →
    (∀ t : Finset S, ∃ y : V, ∀ x ∈ t, x.val = y ∨ G.Adj x.val y) →
    ∃ y : V, ∀ x : S, x.val = y ∨ G.Adj x.val y

def exampleGraph : SimpleGraph (ℕ × Bool) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem main :
    (∀ (Y : Type) [TopologicalSpace Y] [T2Space Y], ¬ NormalSpace Y →
      commonNeighborProperty (coreGraph (nonSepGraph (Wallman Y)))) ∧
    (∀ v, ∃ w, exampleGraph.Adj v w) ∧ ¬ commonNeighborProperty exampleGraph := by
  sorry

end OMA.S_mo_92517_c2
