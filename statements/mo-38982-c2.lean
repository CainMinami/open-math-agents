-- corrects: mo-38982
import Mathlib

/-!
Simple topological question on taking complements inside a simplex, https://mathoverflow.net/questions/38982
Credit: @pankajarm
Background example, not an answer: the claim holds for the standard tropical subdivision of the simplex.
In barycentric coordinates `Δ = {x ∈ ℝ^d : x ≥ 0, ∑ xᵢ = 1}`, let `Pᵢ = {x ∈ Δ : xᵢ is maximal}`. These
convex pieces cover `Δ`, `Pᵢ` contains exactly the vertex `eᵢ`, the open pieces
`Qᵢ = {x ∈ int Δ : xᵢ > xⱼ for j ≠ i}` are pairwise disjoint, and `int Δ \ ⋃ Qᵢ` is exactly the set where the
maximum of the coordinates is attained at least twice (a tropical hyperplane). The `Qᵢ` are given explicitly,
not proved to be the topological interiors; general (non-convex) `Pᵢ` and the PL-homeomorphism are not covered.
-/

namespace OMA.S_mo_38982_c2

/-- The standard simplex in barycentric coordinates. -/
def simplex (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Its open part. -/
def openSimplex (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

/-- The piece where coordinate `i` is maximal. -/
def piece (d : ℕ) (i : Fin d) : Set (Fin d → ℝ) := {x | x ∈ simplex d ∧ ∀ j, x j ≤ x i}

/-- The open piece where coordinate `i` is the strict maximum. -/
def openPiece (d : ℕ) (i : Fin d) : Set (Fin d → ℝ) :=
  {x | x ∈ openSimplex d ∧ ∀ j, j ≠ i → x j < x i}

/-- The tropical hyperplane `max(x₁, …, x_d)` attained at least twice. -/
def tropHyp (d : ℕ) : Set (Fin d → ℝ) := {x | ∃ i j, i ≠ j ∧ x i = x j ∧ ∀ k, x k ≤ x i}

theorem main : ∀ d : ℕ,
    (⋃ i, piece d i) = simplex d ∧
    (∀ i j : Fin d, (Pi.single j (1 : ℝ) ∈ piece d i ↔ j = i)) ∧
    (∀ i, Convex ℝ (piece d i)) ∧
    (∀ i j, i ≠ j → Disjoint (openPiece d i) (openPiece d j)) ∧
    openSimplex d \ (⋃ i, openPiece d i) = openSimplex d ∩ tropHyp d := by
  sorry

end OMA.S_mo_38982_c2
