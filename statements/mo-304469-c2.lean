-- corrects: mo-304469
import Mathlib

/-!
Isometries along the normalized Ricci flow, https://mathoverflow.net/questions/304469
Credit: @pankajarm
Partial answer: the flow preserves isometries, for conformally flat metrics `g = e^(2u) (dx² + dy²)` on the torus `ℝ²/ℤ²` and
for isometries that are Euclidean motions of the plane respecting the lattice. As in Anton Petrunin's comment, this is proved
for every flow `∂ₜ g = -2 Ric(g) + f(t) g` with `f` depending on time only; the normalized Ricci flow is the case
`f(t) = r(t)`, the average scalar curvature (`n = 2`), and the sign printed in the question is the case `f = -r`.
In dimension two `Ric(g) = K g` with `K = -e^(-2u) Δu`, which is how the Ricci tensor is written here.
Other manifolds, dimensions `n ≥ 3`, and isometries that are not Euclidean motions are left open here.
-/

namespace OMA.S_mo_304469_c2

open Set MeasureTheory

/-- The plane, the universal cover of the torus. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 2)

/-- Vectors with integer coordinates. -/
def lattice : Set E := {k | ∀ i, ∃ m : ℤ, k i = m}

/-- The metric `e^(2u) (dx² + dy²)` at the point `x`, applied to the tangent vectors `v, w`. -/
noncomputable def metric (u : E → ℝ) (x v w : E) : ℝ := Real.exp (2 * u x) * inner ℝ v w

/-- Gauss curvature of `e^(2u) (dx² + dy²)`. -/
noncomputable def gauss (u : E → ℝ) (x : E) : ℝ := -Real.exp (-2 * u x) * Laplacian.laplacian u x

/-- Ricci tensor of `e^(2u) (dx² + dy²)`: Gauss curvature times the metric. -/
noncomputable def ricci (u : E → ℝ) (x v w : E) : ℝ := gauss u x * metric u x v w

/-- Average scalar curvature over the torus (scalar curvature `2K`, area element `e^(2u) dx dy`). -/
noncomputable def avgScalar (u : E → ℝ) : ℝ :=
  (∫ x in {x : E | ∀ i, x i ∈ Ico (0 : ℝ) 1}, 2 * gauss u x * Real.exp (2 * u x)) /
    ∫ x in {x : E | ∀ i, x i ∈ Ico (0 : ℝ) 1}, Real.exp (2 * u x)

/-- The metrics `e^(2u(t)) (dx² + dy²)`, `0 ≤ t ≤ T`, live on the torus and solve `∂ₜ g = -2 Ric(g) + f(t) g`;
`u` and its Laplacian are continuous in `(t, x)`, and `u` is `C²` in `x`. -/
def IsFlow (T : ℝ) (f : ℝ → ℝ) (u : ℝ → E → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (u t)) ∧
  ContinuousOn (fun p : ℝ × E => u p.1 p.2) (Icc 0 T ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × E => Laplacian.laplacian (u p.1) p.2) (Icc 0 T ×ˢ univ) ∧
  (∀ t ∈ Icc 0 T, ∀ x, ∀ k ∈ lattice, u t (x + k) = u t x) ∧
  ∀ t ∈ Icc 0 T, ∀ x v w, HasDerivWithinAt (fun s => metric (u s) x v w)
    (-2 * ricci (u t) x v w + f t * metric (u t) x v w) (Icc 0 T) t

/-- `φ` pulls the metric `e^(2u) (dx² + dy²)` back to itself. -/
def PreservesMetric (φ : E → E) (u : E → ℝ) : Prop :=
  ∀ x v w, metric u (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w) = metric u x v w

theorem main :
    ∀ (T : ℝ) (u : ℝ → E → ℝ) (φ : E ≃ᵢ E), (∀ x, ∀ k ∈ lattice, φ (x + k) - φ x ∈ lattice) →
      PreservesMetric φ (u 0) →
      (∀ f : ℝ → ℝ, IsFlow T f u → ∀ t ∈ Icc 0 T, PreservesMetric φ (u t)) ∧
      (IsFlow T (fun t => avgScalar (u t)) u → ∀ t ∈ Icc 0 T, PreservesMetric φ (u t)) := by sorry

end OMA.S_mo_304469_c2
