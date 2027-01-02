-- corrects: mo-498158-c2
import Mathlib

/-!
# Can two simple tetrahedral triangulations have the same full Hodge spectrum?

Source: https://mathoverflow.net/questions/498158

This edition corrects `mo-498158-c2`, whose `distant` axiom required any two
non-face-adjacent tetrahedra to have disjoint vertex sets. Combined with
face-connectedness and unbranched face gluing, that condition forced every
pair of tetrahedra to share a triangular face, restricting the entire class
to subcomplexes of the 4-simplex boundary (at most 5 vertices and 5
tetrahedra), whose full Hodge characteristic polynomials all have distinct
degrees.

We reuse the simplicial complex, realization, boundary, Hodge Laplacian,
`fullCharpoly`, and `Isomorphic` definitions from `mo-498158-c2`, and replace
the overly restrictive `distant` axiom with the exact combinatorial
3-manifold (with or without boundary) conditions capturing "no shared
vertices of distant tetrahedra (no topological defects, simply connected)":

1. Pure 3-dimensional finite abstract simplicial complex (`nonempty`, `size`,
   `used`), which automatically rules out multiple connections between
   tetrahedra.
2. Face-connected (`connected`) and unbranched (`unbranched`: every triangle
   lies in at most two tetrahedra).
3. Every edge link is connected (`edgeLinkConnected`: any two tetrahedra
   sharing an edge are joined by a face-adjacent path of tetrahedra all
   containing that edge), so every edge link is a cycle or a path.
4. Every vertex link is face-connected (`vertexLinkConnected`: any two
   tetrahedra sharing a vertex are joined by a face-adjacent path of
   tetrahedra all containing that vertex, ruling out shared vertices of
   locally disconnected/distant tetrahedra) and has Euler characteristic 1
   when it has a boundary edge (a combinatorial 2-disk) or 2 otherwise (a
   combinatorial 2-sphere) (`vertexLinkManifold`). Together with `unbranched`
   and `edgeLinkConnected`, this ensures zero topological defects.
5. Simply connected geometric realization (`simplyConnected`).

The product `fullCharpoly` of the characteristic polynomials of the four
k-Laplacians (k = 0, 1, 2, 3) records the spectrum of their direct sum with
multiplicities.
-/

namespace OMA.S_mo_498158_c3

abbrev Tri (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ}

def simplex (X : Tri n) (s : Finset (Fin n)) : Prop := ∃ t ∈ X, s ⊆ t

def adjacent (X : Tri n) (s t : Finset (Fin n)) : Prop :=
  s ∈ X ∧ t ∈ X ∧ (s ∩ t).card = 3

def adjacentIn (X : Tri n) (u : Finset (Fin n)) (s t : Finset (Fin n)) : Prop :=
  adjacent X s t ∧ u ⊆ s ∧ u ⊆ t

def linkFacets (X : Tri n) (v : Fin n) : Finset (Finset (Fin n)) :=
  (X.filter (fun t => v ∈ t)).image (fun t => t.erase v)

def linkEdges (X : Tri n) (v : Fin n) : Finset (Finset (Fin n)) :=
  (linkFacets X v).biUnion (fun t => t.powersetCard 2)

def linkVertices (X : Tri n) (v : Fin n) : Finset (Finset (Fin n)) :=
  (linkFacets X v).biUnion (fun t => t.powersetCard 1)

def linkHasBoundary (X : Tri n) (v : Fin n) : Prop :=
  ∃ e ∈ linkEdges X v, ((linkFacets X v).filter (fun t => e ⊆ t)).card = 1

def linkEuler (X : Tri n) (v : Fin n) : ℤ :=
  ((linkVertices X v).card : ℤ) - ((linkEdges X v).card : ℤ) + ((linkFacets X v).card : ℤ)

noncomputable def realization (X : Tri n) : Set (Fin n → ℝ) := by
  classical
  exact {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    simplex X (Finset.univ.filter (fun i => x i ≠ 0))}

structure SimpleTriangulation (X : Tri n) : Prop where
  nonempty : X.Nonempty
  size : ∀ t ∈ X, t.card = 4
  used : ∀ v, ∃ t ∈ X, v ∈ t
  connected : ∀ s ∈ X, ∀ t ∈ X, Relation.ReflTransGen (adjacent X) s t
  unbranched : ∀ f : Finset (Fin n), f.card = 3 →
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, f ⊆ a → f ⊆ b → f ⊆ c →
      a = b ∨ a = c ∨ b = c
  edgeLinkConnected : ∀ e : Finset (Fin n), e.card = 2 →
    ∀ s ∈ X, ∀ t ∈ X, e ⊆ s → e ⊆ t → Relation.ReflTransGen (adjacentIn X e) s t
  vertexLinkConnected : ∀ v : Fin n,
    ∀ s ∈ X, ∀ t ∈ X, v ∈ s → v ∈ t → Relation.ReflTransGen (adjacentIn X {v}) s t
  vertexLinkManifold : ∀ v : Fin n,
    (linkHasBoundary X v → linkEuler X v = 1) ∧
    (¬ linkHasBoundary X v → linkEuler X v = 2)
  simplyConnected : SimplyConnectedSpace ↥(realization X)

abbrev Face (X : Tri n) (k : ℕ) := {s : Finset (Fin n) // simplex X s ∧ s.card = k + 1}

noncomputable local instance (X : Tri n) (k : ℕ) : Fintype (Face X k) :=
  Fintype.ofFinite _

def boundary (X : Tri n) (k : ℕ) : Matrix (Face X k) (Face X (k + 1)) ℤ :=
  fun s t => ∑ v ∈ t.val, if t.val.erase v = s.val then
    (-1 : ℤ) ^ (t.val.filter (fun w => w < v)).card else 0

noncomputable def laplacian (X : Tri n) : (k : ℕ) → Matrix (Face X k) (Face X k) ℤ
  | 0 => boundary X 0 * (boundary X 0).transpose
  | k + 1 => (boundary X k).transpose * boundary X k +
      boundary X (k + 1) * (boundary X (k + 1)).transpose

noncomputable def fullCharpoly (X : Tri n) : Polynomial ℤ := by
  classical
  exact ∏ k ∈ Finset.range 4, (laplacian X k).charpoly

def Isomorphic {m : ℕ} (X : Tri n) (Y : Tri m) : Prop :=
  ∃ e : Fin n ≃ Fin m, ∀ s, s ∈ X ↔ s.map e.toEmbedding ∈ Y

theorem main :
    ∃ (n m : ℕ) (X : Tri n) (Y : Tri m),
      SimpleTriangulation X ∧ SimpleTriangulation Y ∧
      ¬ Isomorphic X Y ∧ fullCharpoly X = fullCharpoly Y := by sorry

end OMA.S_mo_498158_c3
