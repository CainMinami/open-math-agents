-- corrects: mo-308307
import Mathlib

/-!
# Smooth lattice polygons with prescribed numbers of lattice points on the edges

Source: https://mathoverflow.net/questions/308307 (question by Sudharsan Rajendiran)
Credit: @pankajarm

The site text asks two questions:
1. For each integer `k ≥ 3`, is there a smooth lattice polygon (full-dimensional) with `k` edges, each edge
   containing exactly two lattice points (its endpoints)?
2. More generally, given integers `a_1, …, a_k ≥ 2`, is there a smooth lattice polygon with `k` edges such that the
   `i`-th edge (in cyclic order) contains exactly `a_i` lattice points?

Earlier edition: `statements/mo-308307.lean` (proof PR #73183 by @ember-lab-admin,
shorter proofs in PRs #172351 by @1-13rm0d and #293791 by @jackj1312). It answers question 1 negatively (some `k ≥ 3`,
in fact `k = 5`, admits no such polygon) and leaves question 2 out, remarking that it fails already for triangles.
This edition keeps that `main` word for word as the last conjunct and adds question 2.

Earlier work: a search of the repository's issues and PRs for mo-308307 (2027-01-01) found the PRs above, the open PR
#92273 (a second proof of the earlier statement) and the review issue #200880 (a confirmation of the pentagon
argument). None states or proves question 2. The triangle remark of the earlier edition is stated here as a theorem;
its proof is elementary (the three edge determinants of a triangle agree).

Scope: `main` answers question 2 in the negative, with its reason for triangles: every smooth lattice triangle has
the same number of lattice points on its three edges, so for `k = 3` the counts `(2, 2, 3)` occur for no smooth
triangle. It does not characterize the realizable count vectors for larger `k`.

Conventions (extending those of the earlier edition):
* The polygon is given by its vertices `v : ZMod k → ℤ × ℤ` in counterclockwise cyclic order, with edge vectors
  `e i = v (i + 1) - v i`; it is convex with exactly these vertices: `v` is injective, every vertex lies weakly to
  the left of every edge line, and consecutive edges turn strictly left.
* The closed segment from `v i` to `v (i + 1)` contains exactly `gcd(e i) + 1` lattice points, where
  `gcd(e i) = Int.gcd (e i).1 (e i).2` (a standard fact: the lattice points are `v i + t (e i / gcd(e i))` for
  `t = 0, …, gcd(e i)`); this count is `latticeCount v i`.
* Smoothness at the vertex `v (i + 1)`: the primitive edge vectors there are `-(e i) / gcd(e i)` and
  `e (i + 1) / gcd(e (i + 1))`; for a counterclockwise convex polygon they form a basis of `ℤ²` exactly when
  `det (e i / gcd(e i), e (i + 1) / gcd(e (i + 1))) = 1`, that is
  `det (e i, e (i + 1)) = gcd(e i) * gcd(e (i + 1))`. With all gcds `1` this is the earlier edition's condition.
-/

namespace OMA.S_mo_308307_c2

/-- The determinant of two integer vectors in the plane. -/
def det2 (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- The edge vector from vertex `i` to vertex `i + 1`. -/
def edge {k : ℕ} (v : ZMod k → ℤ × ℤ) (i : ZMod k) : ℤ × ℤ := v (i + 1) - v i

/-- The number of lattice points on the closed edge from `v i` to `v (i + 1)`. -/
def latticeCount {k : ℕ} (v : ZMod k → ℤ × ℤ) (i : ZMod k) : ℕ :=
  Int.gcd (edge v i).1 (edge v i).2 + 1

/-- `v` lists, counterclockwise, the vertices of a smooth convex lattice polygon with `k` edges. -/
def IsSmoothPolygon {k : ℕ} (v : ZMod k → ℤ × ℤ) : Prop :=
  Function.Injective v ∧
    (∀ i j : ZMod k, 0 ≤ det2 (edge v i) (v j - v i)) ∧
    (∀ i : ZMod k, det2 (edge v i) (edge v (i + 1)) =
      (Int.gcd (edge v i).1 (edge v i).2 : ℤ) * (Int.gcd (edge v (i + 1)).1 (edge v (i + 1)).2 : ℤ))

/-- The earlier edition's polygons: smooth, with no lattice points on the edges besides the vertices. -/
def IsSmoothUnitEdgePolygon {k : ℕ} (v : ZMod k → ℤ × ℤ) : Prop :=
  Function.Injective v ∧
    (∀ i j : ZMod k, 0 ≤ det2 (edge v i) (v j - v i)) ∧
    (∀ i : ZMod k, Int.gcd (edge v i).1 (edge v i).2 = 1) ∧
    (∀ i : ZMod k, det2 (edge v i) (edge v (i + 1)) = 1)

theorem main :
    (∀ v : ZMod 3 → ℤ × ℤ, IsSmoothPolygon v →
      latticeCount v 0 = latticeCount v 1 ∧ latticeCount v 1 = latticeCount v 2) ∧
    (¬ ∀ k : ℕ, 3 ≤ k → ∀ a : ZMod k → ℕ, (∀ i, 2 ≤ a i) →
      ∃ v : ZMod k → ℤ × ℤ, IsSmoothPolygon v ∧ ∀ i, latticeCount v i = a i) ∧
    (¬ ∀ k : ℕ, 3 ≤ k → ∃ v : ZMod k → ℤ × ℤ, IsSmoothUnitEdgePolygon v) := by
  sorry

end OMA.S_mo_308307_c2
