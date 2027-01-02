-- corrects: mo-54173
import Mathlib

/-!
# Dehn-Sommerville and Euler characteristic of a closed 3-manifold triangulation

Source: https://mathoverflow.net/questions/54173
Credit: @yhay81

The parent statement `mo-54173` was a 3-line `omega` stub that assumed `F = 2 * T` and
`V - E + F - T = 0` as axiom fields of a 4-number record and deduced `T = E - V`.

This corrected edition states the genuine combinatorial theorem for a finite pure
3-dimensional simplicial complex `T : Finset (Finset (Fin n))` (where each tetrahedron
has 4 vertices, with derived `faces`, `edges`, and `verts`): assuming only the two
combinatorial closed-3-manifold conditions
1. every triangular face lies in exactly 2 tetrahedra (no boundary), and
2. every vertex link has Euler characteristic 2 (`e_v - f_v + t_v = 2`),
it states that:
- `faces.card = 2 * T.card`,
- `(verts.card : ℤ) - edges.card + faces.card - T.card = 0`, and
- `(T.card : ℤ) = edges.card - verts.card`.

Not covered: topological classification of closed 3-manifolds or non-simplicial cell complexes.
-/

namespace OMA.S_mo_54173_c2

/-- The set of triangular faces (3-element subsets of tetrahedra). -/
def faces {n : ℕ} (T : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  T.biUnion fun t => t.powersetCard 3

/-- The set of edges (2-element subsets of tetrahedra). -/
def edges {n : ℕ} (T : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  T.biUnion fun t => t.powersetCard 2

/-- The set of vertices appearing in at least one tetrahedron. -/
def verts {n : ℕ} (T : Finset (Finset (Fin n))) : Finset (Fin n) :=
  T.biUnion id

theorem main :
    ∀ (n : ℕ) (T : Finset (Finset (Fin n))),
      (∀ t ∈ T, t.card = 4) →
      (∀ f ∈ faces T, (T.filter fun t => f ⊆ t).card = 2) →
      (∀ v ∈ verts T,
        ((edges T).filter fun e => v ∈ e).card -
          (((faces T).filter fun f => v ∈ f).card : ℤ) +
          ((T.filter fun t => v ∈ t).card : ℤ) = 2) →
      (faces T).card = 2 * T.card ∧
      ((verts T).card : ℤ) - (edges T).card + (faces T).card - T.card = 0 ∧
      (T.card : ℤ) = (edges T).card - (verts T).card := by
  sorry

end OMA.S_mo_54173_c2
