-- corrects: mo-325829
import Mathlib

/-!
Polygons whose n-fold magnification is tiled by n² copies, https://mathoverflow.net/questions/325829
Credit: @pankajarm
Partial answer. `Tiles P n` says that `n • P` (area n² times larger) is the union of n² congruent copies of `P`
(images under isometries of the plane) whose interiors are pairwise disjoint. We prove: every triangle and every
parallelogram has this property for all n ≥ 1; the property for m and for n gives it for m * n; the L made of three
unit squares (Gerry Myerson's comment) has it for every power of 2. The L for other n, and a classification of all
polygons with the property, are left open here.
-/

namespace OMA.S_mo_325829_c2

open scoped Pointwise

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `n • P` is covered by `n ^ 2` congruent copies of `P` with pairwise disjoint interiors. -/
def Tiles (P : Set Plane) (n : ℕ) : Prop :=
  ∃ e : Fin (n ^ 2) → (Plane ≃ᵢ Plane),
    (n : ℝ) • P = ⋃ i, e i '' P ∧
    Pairwise fun i j => Disjoint (interior (e i '' P)) (interior (e j '' P))

/-- The parallelogram with corner `A` and sides `u`, `v`. -/
def parallelogram (A u v : Plane) : Set Plane :=
  {p | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, p = A + s • u + t • v}

/-- The union of the unit squares with lower left corners (0,0), (1,0), (0,1). -/
def ell : Set Plane :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ ((p 0 ≤ 2 ∧ p 1 ≤ 1) ∨ (p 0 ≤ 1 ∧ p 1 ≤ 2))}

theorem main :
    (∀ A B C : Plane, AffineIndependent ℝ ![A, B, C] →
      ∀ n : ℕ, 0 < n → Tiles (convexHull ℝ {A, B, C}) n) ∧
    (∀ A u v : Plane, LinearIndependent ℝ ![u, v] →
      ∀ n : ℕ, 0 < n → Tiles (parallelogram A u v) n) ∧
    (∀ (P : Set Plane) (m n : ℕ), Tiles P m → Tiles P n → Tiles P (m * n)) ∧
    (∀ k : ℕ, Tiles ell (2 ^ k)) := by sorry

end OMA.S_mo_325829_c2
