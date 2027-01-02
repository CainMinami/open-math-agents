-- corrects: mo-164812
import Mathlib

/-!
# A question on Hilbert geometries as metric-measure spaces
Source: https://mathoverflow.net/questions/164812, asked by alvarezpaiva.

A Hilbert geometry is the interior of a convex body `K ⊂ ℝⁿ` with the metric
`d(x, y) = ½ log((|x - b| / |y - b|) · (|y - a| / |x - a|))`, where `a` and `b` are the points in
which the straight line through `x` and `y` meets the boundary of `K`, with `x` in the segment
`[a, y]` and `y` in the segment `[x, b]`. The asker takes two metric balls `B₁`, `B₂` of the same
finite Hausdorff measure `ν > 0` and forms `(B₁ + B₂)/2`, the set of the midpoints, for the Hilbert
metric, of all line segments with one endpoint in `B₁` and the other in `B₂`. He asks whether the
Hausdorff measure of `(B₁ + B₂)/2` is never greater than `ν`. In the comments Suvrit expected the
answer "yes" and asked what "midpoint" means (he guessed the minimiser of `d(x, a)² + d(x, b)²`);
the asker replied that he means the metric midpoint, for the Hilbert metric, of the line segment
(the distances to the boundary points being infinite).

The earlier statement mo-164812 put the Hilbert metric on the subtype `interior K`, which already
carries the Euclidean subspace metric, and its balls, midpoint condition and Hausdorff measure were
elaborated with that Euclidean metric rather than with the Hilbert metric.

How `main` matches the question.
* `HilbertPoint K` is the set of interior points of `K`, as a new type with no metric of its own.
  `main` is stated for every metric `m` on it that obeys the cross-ratio formula of the source
  (`IsHilbertMetric K`). The formula determines `m` completely, and by Hilbert's classical theorem it
  does define a metric for every convex body, so this is exactly "for the Hilbert metric `d_K`". All
  balls, distances, diameters and Hausdorff measures below are those of `m` (it is the only metric
  instance on `HilbertPoint K`).
* The boundary points `a`, `b` are frontier points of `K` with `x` strictly between `a` and `y` and
  `y` strictly between `x` and `b`. For a convex body and an interior chord these are unique.
* "Hausdorff measure" is the `n`-dimensional Hausdorff measure of the metric space `(int K, d_K)`
  (Mathlib's `μH[n]` for the metric `m`, with the Borel σ-algebra of `m`); `n` is the dimension in
  which metric balls have finite positive measure. Mathlib's `μH` is not normalised by the volume of
  a unit ball; a constant factor does not matter, since only measures in the same space are compared.
* "Metric ball" is read as an open or a closed ball of `m`, with any centre and any radius; `B₁` and
  `B₂` may be of either kind. The hypotheses `μH[n] B₁ = μH[n] B₂ = ν` with `0 < ν < ∞` are those of
  the source.
* `midpointSet B₁ B₂` is `(B₁ + B₂)/2`: the points `z` on the Euclidean segment `[x, y]` with
  `d(x, z) = d(z, y) = d(x, y)/2`, for some `x ∈ B₁` and `y ∈ B₂`.
* `n` and `K` are arbitrary, with `K` compact, convex and with nonempty interior (a convex body).
  No other hypothesis is added.
Prior work: none found on this question. That the Hilbert geometry of a simplex is isometric to a
normed space is classical (P. de la Harpe, "On Hilbert's metric for simplices", 1993; T. Foertsch
and A. Karlsson, "Hilbert metrics and Minkowski norms", J. Geom. 83 (2005)).
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_164812_c2

open MeasureTheory

/-- Euclidean `n`-space `ℝⁿ`. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The points of the interior of `K`, as a type that carries no metric of its own (the Hilbert
metric is supplied separately). -/
structure HilbertPoint {n : ℕ} (K : Set (Point n)) where
  /-- the point of `ℝⁿ` -/
  pt : Point n
  /-- it lies in the interior of `K` -/
  mem : pt ∈ interior K

/-- The metric of `HilbertPoint K` is the Hilbert metric of `K`: for distinct interior points `x`,
`y` there are boundary points `a`, `b` of `K` such that `a, x, y, b` lie on the line through `x` and
`y` in this order (`x` strictly between `a` and `y`, `y` strictly between `x` and `b`), and
`d(x, y) = ½ log((|x - b| / |y - b|) · (|y - a| / |x - a|))` with Euclidean lengths. -/
def IsHilbertMetric {n : ℕ} (K : Set (Point n)) [MetricSpace (HilbertPoint K)] : Prop :=
  ∀ x y : HilbertPoint K, x ≠ y →
    ∃ a ∈ frontier K, ∃ b ∈ frontier K,
      x.pt ∈ openSegment ℝ a y.pt ∧ y.pt ∈ openSegment ℝ x.pt b ∧
      dist x y = 1 / 2 * Real.log (‖x.pt - b‖ / ‖y.pt - b‖ * (‖y.pt - a‖ / ‖x.pt - a‖))

/-- A metric ball: an open ball `{z | d(z, c) < r}` or a closed ball `{z | d(z, c) ≤ r}`. -/
def IsMetricBall {X : Type*} [MetricSpace X] (B : Set X) : Prop :=
  ∃ (c : X) (r : ℝ), B = Metric.ball c r ∨ B = Metric.closedBall c r

/-- The `d`-dimensional Hausdorff measure of a set `S` of the metric space `HilbertPoint K`
(Mathlib's `μH[d]`, for the metric of `HilbertPoint K` and its Borel σ-algebra). -/
noncomputable def hausdorff {n : ℕ} {K : Set (Point n)} [MetricSpace (HilbertPoint K)] (d : ℝ)
    (S : Set (HilbertPoint K)) : ENNReal :=
  letI : MeasurableSpace (HilbertPoint K) := borel (HilbertPoint K)
  haveI : BorelSpace (HilbertPoint K) := ⟨rfl⟩
  μH[d] S

/-- The set `(B₁ + B₂)/2` of the source: all points `z` that are the metric midpoint of a line
segment `[x, y]` with `x ∈ B₁` and `y ∈ B₂`, that is, `z` lies on the Euclidean segment from `x` to
`y` and `d(x, z) = d(z, y) = d(x, y)/2`. -/
def midpointSet {n : ℕ} {K : Set (Point n)} [MetricSpace (HilbertPoint K)]
    (B₁ B₂ : Set (HilbertPoint K)) : Set (HilbertPoint K) :=
  {z | ∃ x ∈ B₁, ∃ y ∈ B₂, z.pt ∈ segment ℝ x.pt y.pt ∧
    dist x z = dist x y / 2 ∧ dist z y = dist x y / 2}

/-- In every Hilbert geometry `(int K, d_K)` in `ℝⁿ`, if two metric balls `B₁`, `B₂` both have
`n`-dimensional Hausdorff measure `ν` with `0 < ν < ∞`, then the set `(B₁ + B₂)/2` of Hilbert
midpoints of the line segments from `B₁` to `B₂` has Hausdorff measure at most `ν`. -/
theorem main :
    ∀ (n : ℕ) (K : Set (Point n)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∀ (m : MetricSpace (HilbertPoint K)), IsHilbertMetric K →
    ∀ (B₁ B₂ : Set (HilbertPoint K)) (ν : ENNReal), IsMetricBall B₁ → IsMetricBall B₂ →
      0 < ν → ν < ⊤ → hausdorff (n : ℝ) B₁ = ν → hausdorff (n : ℝ) B₂ = ν →
      hausdorff (n : ℝ) (midpointSet B₁ B₂) ≤ ν := by
  sorry

end OMA.S_mo_164812_c2
