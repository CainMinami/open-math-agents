-- corrects: mo-20098
import Mathlib

/-!
MathOverflow 20098, https://mathoverflow.net/questions/20098

An alternative simplicial model is the order complex of the nonempty members
(barycentric subdivision). Its faces are precisely the possible chains of
positive level sets of edge weights supported on a member. Below each member
one gets the full subdivision of its simplex. Mathlib omits the empty face.

For clutters we can instead label vertices by downward closed families on
the original ground set. The order is inclusion of facet sets, since deletion
removes edges, not arbitrary subfaces. The last clause treats the matching
application with nonempty blocks, including the empty partition for n = 0.
-/
namespace OMA.S_mo_20098_c2

abbrev Edge (n : ℕ) := Finset (Fin n)
abbrev Hypergraph (n : ℕ) := Finset (Edge n)

variable {n : ℕ}

def Flag (C : Finset (Hypergraph n)) : Prop :=
  C.Nonempty ∧ (∀ G ∈ C, G.Nonempty) ∧
    ∀ G ∈ C, ∀ H ∈ C, G ⊆ H ∨ H ⊆ G

def level (w : Edge n → ℕ) (k : ℕ) : Hypergraph n :=
  Finset.univ.filter fun e => k ≤ w e

def Clutter (G : Hypergraph n) : Prop :=
  ∀ e ∈ G, ∀ f ∈ G, e ⊆ f → e = f

def generated (G : Hypergraph n) : Hypergraph n :=
  Finset.univ.filter fun e => ∃ f ∈ G, e ⊆ f

def facets (D : Hypergraph n) : Hypergraph n :=
  D.filter fun e => ∀ f ∈ D, e ⊆ f → f ⊆ e

def Downward (D : Hypergraph n) : Prop :=
  ∀ e ∈ D, ∀ f ⊆ e, f ∈ D

def Matching (G : Hypergraph n) : Prop :=
  (∀ e ∈ G, e.Nonempty) ∧ ∀ e ∈ G, ∀ f ∈ G, e ≠ f → Disjoint e f

theorem main : ∀ n : ℕ, ∃ K : Set (Hypergraph n) → PreAbstractSimplicialComplex (Hypergraph n),
    (∀ F, (∀ G ∈ F, ∀ H ⊆ G, H ∈ F) →
      (∀ C, C ∈ K F ↔ Flag C ∧ ∀ G ∈ C, G ∈ F) ∧
      (∀ C, C ∈ K F ↔ ∃ w : Edge n → ℕ, (level w 1).Nonempty ∧ level w 1 ∈ F ∧
        ∀ G, G ∈ C ↔ G.Nonempty ∧ ∃ k : ℕ, 0 < k ∧ level w k = G) ∧
      (∀ G ∈ F, ∀ C, (∀ H ∈ C, H ⊆ G) → (C ∈ K F ↔ Flag C)) ∧
      (∀ C, C ∈ K {G ∈ F | Clutter G} ↔
        ∃ B : Finset (Hypergraph n), B.Nonempty ∧ C = B.image facets ∧
          (∀ D ∈ B, Downward D ∧ (facets D).Nonempty ∧ facets D ∈ F) ∧
          ∀ D ∈ B, ∀ E ∈ B, facets D ⊆ facets E ∨ facets E ⊆ facets D)) ∧
    (∀ G : Hypergraph n, Clutter G ↔ facets (generated G) = G) ∧
    (∀ D : Hypergraph n, Downward D ↔ generated (facets D) = D) ∧
    (∀ G : Hypergraph n, Matching G → Clutter G ∧
      (Maximal Matching G ↔ ∀ v : Fin n, ∃! e, e ∈ G ∧ v ∈ e)) := by
  sorry

end OMA.S_mo_20098_c2
