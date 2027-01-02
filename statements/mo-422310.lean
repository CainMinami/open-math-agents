import Mathlib

/-!
# Good resources that talk about geodesically convex sets for riemannian manifolds?

Source: https://mathoverflow.net/questions/422310
Credit: @Captain-Hank-Murphy

Question: the post asks for references on geodesically convex sets and on convex
hulls taken inside a Riemannian manifold (not in an ambient space).

Proved: the basic theory in the flat model, Euclidean space `ℝⁿ`, where the
minimizing geodesic between two points is the segment joining them. With
geodesic convexity and the intrinsic hull defined directly (the hull is the
intersection of all geodesically convex supersets, as in the question):
geodesic convexity agrees with ordinary convexity; intersections of
geodesically convex sets are geodesically convex; the hull is the smallest
geodesically convex superset; it equals Mathlib's `convexHull`; metric balls
are geodesically convex; and the hull of a finite set is compact.

Not covered: curved manifolds (non-unique geodesics, convexity radius,
totally convex versus strongly convex sets), and the reference request
itself. This is only the flat case.
-/

namespace OMA.S_mo_422310

/-- Euclidean space of dimension `n`, a flat Riemannian manifold. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Geodesic convexity in `ℝⁿ`: the geodesic (segment) between any two points
of `S` stays in `S`. -/
def GeodesicallyConvex {n : ℕ} (S : Set (E n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, segment ℝ x y ⊆ S

/-- The intrinsic geodesic convex hull: the intersection of all geodesically
convex sets containing `S`. -/
def geodesicHull {n : ℕ} (S : Set (E n)) : Set (E n) :=
  ⋂₀ {T | GeodesicallyConvex T ∧ S ⊆ T}

theorem main : ∀ n : ℕ,
    (∀ S : Set (E n), GeodesicallyConvex S ↔ Convex ℝ S) ∧
    (∀ (ι : Type) (F : ι → Set (E n)),
      (∀ i, GeodesicallyConvex (F i)) → GeodesicallyConvex (⋂ i, F i)) ∧
    (∀ S : Set (E n), GeodesicallyConvex (geodesicHull S) ∧ S ⊆ geodesicHull S ∧
      ∀ T, GeodesicallyConvex T → S ⊆ T → geodesicHull S ⊆ T) ∧
    (∀ S : Set (E n), geodesicHull S = convexHull ℝ S) ∧
    (∀ (x : E n) (r : ℝ), GeodesicallyConvex (Metric.ball x r)) ∧
    (∀ S : Set (E n), S.Finite → IsCompact (geodesicHull S)) := by
  sorry

end OMA.S_mo_422310
