-- corrects: mo-236514
import Mathlib

/-!
MathOverflow 236514. A set system characterization of fixed points of the
k-clique graph operation, including infinite graphs. The blocks are indexed
by the original vertices. Their k-fold intersections encode points and
their (k-1)-fold intersections give a clique cover of the edges.
-/
namespace OMA.S_mo_236514_c2

variable {V : Type} (G : SimpleGraph V) (k : ℕ)

abbrev Cliques := {s : Finset V // s.card = k ∧ G.IsClique (s : Set V)}

open scoped Classical in
noncomputable def H : SimpleGraph (Cliques G k) where
  Adj a b := a ≠ b ∧ (a.val ∩ b.val).card = k - 1
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def meet (A : V → Set V) (s : Finset V) : Set V :=
  {x | ∀ i ∈ s, x ∈ A i}

/-- Each point lies in exactly k blocks. Blocks with nonadjacent distinct
indices are disjoint. Each k-clique of indices cuts out a singleton.
The intersections of k-1 blocks are cliques covering all edges. -/
def BlockCriterion : Prop :=
  ∃ A : V → Set V,
    (∀ x, ∃ s : Finset V, s.card = k ∧ ∀ i, i ∈ s ↔ x ∈ A i) ∧
    (∀ i j, i ≠ j → ¬ G.Adj i j → Disjoint (A i) (A j)) ∧
    (∀ s : Finset V, s.card = k → G.IsClique (s : Set V) → ∃! x, x ∈ meet A s) ∧
    (∀ t : Finset V, t.card = k - 1 → G.IsClique (meet A t)) ∧
    (∀ x y, G.Adj x y → ∃ t : Finset V, t.card = k - 1 ∧ x ∈ meet A t ∧ y ∈ meet A t)

theorem main : ∀ (V : Type) (G : SimpleGraph V) (k : ℕ),
    Nonempty (G ≃g H G k) ↔ BlockCriterion G k := by sorry

end OMA.S_mo_236514_c2
