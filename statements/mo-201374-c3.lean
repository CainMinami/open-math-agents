-- corrects: mo-201374-c2
import Mathlib

/-!
Thales Style Level Sets, https://mathoverflow.net/questions/201374

This statement fixes the incompleteness of `mo-201374-c2`, which only evaluated the inner
integration of the defining double integral to obtain a one-dimensional strip quadrature,
without giving explicit equations or geometric characterizations for either level set.

For a planar region `S ⊆ ℝ²` embedded in the plane `z = 0` and a fixed solid angle `q > 0`,
we determine the three-dimensional level set `levelSet S q` of eye positions `p ∈ ℝ³ \ (S × {0})`
from which `S` subtends solid angle `q`, for both test regions of the question:

1. **Disk** `disk R = {(x, y) : x² + y² ≤ R²}` (`R > 0`):
   - Exact closed-form equation in cylindrical coordinates via complete elliptic integrals of the
     first and third kinds (Paxton's formula).
   - Complete range and geometry: empty for `q ≥ 2π`; for `0 < q < 2π`, an axisymmetric,
     `z`-symmetric, strictly star-shaped surface of revolution around the `z`-axis meeting every
     non-horizontal ray from the origin in a unique point, with exact axial intercept
     `z₀ = R (2π - q) / √(q (4π - q))` (giving the hemisphere apex `(0, 0, R)` at
     `q = (2 - √2)π`), closure meeting `z = 0` in precisely the equatorial rim circle
     `x² + y² = R²`, and conical contact angle `q / 2` along rays from the rim.
   - Complete refutation of the hemisphere and circular-ellipsoid conjectures: for every
     `0 < q < 2π`, no nonzero quadratic polynomial in `(x, y, z)` vanishes on the upper level set
     `{p ∈ levelSet (disk R) q : p 2 > 0}`.

2. **Two congruent separated rectangles**
   `twoRects b w g = ([-g - w, -g] × [-b, b]) ∪ ([g, g + w] × [-b, b])` (`b, w, g > 0`):
   - Exact elementary closed-form equation as a sum of eight `arctan` terms (with no integrals).
   - Complete range, coordinate symmetries, exact boundary in `z = 0` equal to the frontier of the
     two rectangles, and exact topological bifurcation across the midplane `x = 0` at the critical
     axial maximum `q_crit ∈ (0, 2π)`: for `q > q_crit` the upper level set is separated by
     `x = 0` into two mirror-image parts over the two rectangles, at `q = q_crit` it touches the
     midplane exclusively on the `z`-axis, and for `0 < q < q_crit` it crosses the positive
     `z`-axis at least twice (arching over the gap between the rectangles).

The type alias `Eye` is reused from `mo-201374-c2`.
-/

namespace OMA.S_mo_201374_c3

/-- Observer position in three-dimensional Euclidean space. -/
abbrev Eye := EuclideanSpace ℝ (Fin 3)

/-- Construct an eye position from Cartesian coordinates `(x, y, z)`. -/
def eye (x y z : ℝ) : Eye := WithLp.toLp 2 ![x, y, z]

/-- Solid angle in steradians subtended by a measurable planar region `S ⊆ ℝ²` in the plane
`z = 0` as viewed from `p ∈ ℝ³`. Coplanar eyes outside `S` see solid angle `0`. -/
noncomputable def solidAngle (S : Set (ℝ × ℝ)) (p : Eye) : ℝ :=
  if p 2 = 0 then 0
  else ∫ q in S, |p 2| / (Real.sqrt ((q.1 - p 0) ^ 2 + (q.2 - p 1) ^ 2 + (p 2) ^ 2)) ^ 3

/-- The closed disk of radius `R` centered at the origin in `z = 0`. -/
def disk (R : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}

/-- Two congruent rectangles of height `2b` and width `w` separated by a horizontal gap `2g`. -/
def twoRects (b w g : ℝ) : Set (ℝ × ℝ) :=
  (Set.Icc (-g - w) (-g) ×ˢ Set.Icc (-b) b) ∪ (Set.Icc g (g + w) ×ˢ Set.Icc (-b) b)

/-- The level set of points in `ℝ³ \ (S × {0})` from which `S` subtends solid angle `q`. -/
def levelSet (S : Set (ℝ × ℝ)) (q : ℝ) : Set Eye :=
  {p | (p 2 = 0 → (p 0, p 1) ∉ S) ∧ solidAngle S p = q}

/-- Complete elliptic integral of the first kind `K(m)` (in parameter convention `m = k²`). -/
noncomputable def ellipK (m : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - m * (Real.sin t) ^ 2)

/-- Complete elliptic integral of the third kind `Π(n, m)`. -/
noncomputable def ellipPi (n m : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2),
    1 / ((1 - n * (Real.sin t) ^ 2) * Real.sqrt (1 - m * (Real.sin t) ^ 2))

/-- Paxton's closed-form elliptic-integral formula for the solid angle subtended by a disk of
radius `R` at cylindrical distance `ρ ≥ 0` and vertical distance `h > 0`. -/
noncomputable def diskPaxton (R ρ h : ℝ) : ℝ :=
  let L := Real.sqrt ((R + ρ) ^ 2 + h ^ 2)
  let m := 4 * R * ρ / ((R + ρ) ^ 2 + h ^ 2)
  let n := 4 * R * ρ / (R + ρ) ^ 2
  if ρ < R then
    2 * Real.pi - (2 * h / L) * (ellipK m + ((R - ρ) / (R + ρ)) * ellipPi n m)
  else if ρ = R then
    Real.pi - (2 * h / L) * ellipK m
  else
    -((2 * h / L) * (ellipK m + ((R - ρ) / (R + ρ)) * ellipPi n m))

/-- Elementary corner antiderivative for the solid angle of an axis-aligned rectangle. -/
noncomputable def rectCorner (u v h : ℝ) : ℝ :=
  Real.arctan (u * v / (h * Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2)))

/-- Closed-form solid angle of the rectangle `[a₁, a₂] × [b₁, b₂]` in `z = 0` from `p` (`p 2 ≠ 0`). -/
noncomputable def rectFormula (a₁ a₂ b₁ b₂ : ℝ) (p : Eye) : ℝ :=
  let h := |p 2|
  rectCorner (a₂ - p 0) (b₂ - p 1) h
    - rectCorner (a₁ - p 0) (b₂ - p 1) h
    - rectCorner (a₂ - p 0) (b₁ - p 1) h
    + rectCorner (a₁ - p 0) (b₁ - p 1) h

/-- Closed-form elementary formula (eight `arctan` terms) for the solid angle of `twoRects b w g`. -/
noncomputable def twoRectsFormula (b w g : ℝ) (p : Eye) : ℝ :=
  rectFormula (-g - w) (-g) (-b) b p + rectFormula g (g + w) (-b) b p

/-- Complete characterization of the solid-angle level sets for both test regions of MO 201374:
exact equations, ranges, symmetries, boundaries, star-shapedness and non-quadric refutation for
the disk, and exact closed-form equation and topological bifurcation for the two rectangles. -/
theorem main :
    ∀ R b w g : ℝ, 0 < R → 0 < b → 0 < w → 0 < g →
    ∃ q_crit z_star : ℝ,
      0 < q_crit ∧ q_crit < 2 * Real.pi ∧ 0 < z_star ∧
      twoRectsFormula b w g (eye 0 0 z_star) = q_crit ∧
      (∀ p : Eye, p 0 = 0 → p 2 ≠ 0 → twoRectsFormula b w g p ≤ q_crit) ∧
      ∀ q : ℝ, 0 < q →
        -- Part 1 (disk of radius R)
        (∀ p : Eye,
          p ∈ levelSet (disk R) q ↔
            p 2 ≠ 0 ∧ diskPaxton R (Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) |p 2| = q) ∧
        (2 * Real.pi ≤ q → levelSet (disk R) q = ∅) ∧
        (q < 2 * Real.pi →
          (∀ p p' : Eye, p 0 ^ 2 + p 1 ^ 2 = p' 0 ^ 2 + p' 1 ^ 2 → |p 2| = |p' 2| →
            (p ∈ levelSet (disk R) q ↔ p' ∈ levelSet (disk R) q)) ∧
          (∀ u : Eye, ‖u‖ = 1 → u 2 ≠ 0 →
            ∃! r : ℝ, 0 < r ∧ (r • u) ∈ levelSet (disk R) q) ∧
          (∀ z : ℝ, 0 < z →
            (eye 0 0 z ∈ levelSet (disk R) q ↔
              z = R * (2 * Real.pi - q) / Real.sqrt (q * (4 * Real.pi - q)))) ∧
          (∀ p : Eye, p 2 = 0 →
            (p ∈ closure (levelSet (disk R) q) ↔ p 0 ^ 2 + p 1 ^ 2 = R ^ 2)) ∧
          (∀ α : ℝ, 0 < α → α < Real.pi →
            Filter.Tendsto
              (fun ε : ℝ => solidAngle (disk R) (eye (R + ε * Real.cos α) 0 (ε * Real.sin α)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * α))) ∧
          (∀ a00 a11 a22 a01 a02 a12 b0 b1 b2 d : ℝ,
            (∀ p ∈ levelSet (disk R) q, 0 < p 2 →
              a00 * p 0 ^ 2 + a11 * p 1 ^ 2 + a22 * p 2 ^ 2 +
              a01 * p 0 * p 1 + a02 * p 0 * p 2 + a12 * p 1 * p 2 +
              b0 * p 0 + b1 * p 1 + b2 * p 2 + d = 0) →
            a00 = 0 ∧ a11 = 0 ∧ a22 = 0 ∧ a01 = 0 ∧ a02 = 0 ∧
            a12 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ d = 0)) ∧
        -- Part 2 (two congruent separated rectangles)
        (∀ p : Eye,
          p ∈ levelSet (twoRects b w g) q ↔
            p 2 ≠ 0 ∧ twoRectsFormula b w g p = q) ∧
        (2 * Real.pi ≤ q → levelSet (twoRects b w g) q = ∅) ∧
        (q < 2 * Real.pi →
          (∀ p p' : Eye, |p 0| = |p' 0| → |p 1| = |p' 1| → |p 2| = |p' 2| →
            (p ∈ levelSet (twoRects b w g) q ↔ p' ∈ levelSet (twoRects b w g) q)) ∧
          (∀ p : Eye, p 2 = 0 →
            (p ∈ closure (levelSet (twoRects b w g) q) ↔
              (p 0, p 1) ∈ frontier (twoRects b w g))) ∧
          (q_crit < q →
            (∀ p ∈ levelSet (twoRects b w g) q, p 0 ≠ 0) ∧
            (∃ p ∈ levelSet (twoRects b w g) q, 0 < p 0 ∧ 0 < p 2) ∧
            (∃ p ∈ levelSet (twoRects b w g) q, p 0 < 0 ∧ 0 < p 2)) ∧
          (q = q_crit →
            (∃ p ∈ levelSet (twoRects b w g) q, p 0 = 0 ∧ 0 < p 2) ∧
            (∀ p ∈ levelSet (twoRects b w g) q, p 0 = 0 → p 1 = 0)) ∧
          (q < q_crit →
            ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ z₁ < z_star ∧ z_star < z₂ ∧
              eye 0 0 z₁ ∈ levelSet (twoRects b w g) q ∧
              eye 0 0 z₂ ∈ levelSet (twoRects b w g) q)) := by sorry

end OMA.S_mo_201374_c3
