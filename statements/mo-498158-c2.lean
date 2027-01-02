-- corrects: mo-498158
import Mathlib

/-!
# Can two simple tetrahedral triangulations have the same full Hodge spectrum?

https://mathoverflow.net/questions/498158

We use the face-adjacency reading of "distant" in review 214041.
Distinct tetrahedra at dual graph distance at least two must have disjoint
vertex sets. The post gives no numerical cutoff. This reading is stronger
than connected vertex links alone. We also require unbranched face gluings.

A finite set of four-element facets represents its entire downward closure,
so there are no repeated tetrahedra or multiple identifications of a face.
All vertices are used. Both vertex and tetrahedron counts are independent. The product
of characteristic polynomials records the direct sum with multiplicities,
without requiring a degree-preserving match.
-/

namespace OMA.S_mo_498158_c2

abbrev Tri (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ}

def simplex (X : Tri n) (s : Finset (Fin n)) : Prop := ∃ t ∈ X, s ⊆ t

def adjacent (X : Tri n) (s t : Finset (Fin n)) : Prop :=
  s ∈ X ∧ t ∈ X ∧ (s ∩ t).card = 3

noncomputable def realization (X : Tri n) : Set (Fin n → ℝ) := by
  classical
  exact {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    simplex X (Finset.univ.filter (fun i => x i ≠ 0))}

structure SimpleGluing (X : Tri n) : Prop where
  nonempty : X.Nonempty
  size : ∀ t ∈ X, t.card = 4
  used : ∀ v, ∃ t ∈ X, v ∈ t
  connected : ∀ s ∈ X, ∀ t ∈ X, Relation.ReflTransGen (adjacent X) s t
  distant : ∀ s ∈ X, ∀ t ∈ X, s ≠ t → ¬ adjacent X s t → Disjoint s t
  unbranched : ∀ f : Finset (Fin n), f.card = 3 →
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, f ⊆ a → f ⊆ b → f ⊆ c →
      a = b ∨ a = c ∨ b = c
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
      SimpleGluing X ∧ SimpleGluing Y ∧
      ¬ Isomorphic X Y ∧ fullCharpoly X = fullCharpoly Y := by sorry

end OMA.S_mo_498158_c2
