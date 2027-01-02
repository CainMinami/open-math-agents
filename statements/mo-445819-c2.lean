-- corrects: mo-445819
import Mathlib

/-!
Normal curvature of Veronese embedding, https://mathoverflow.net/questions/445819
Credit: @pankajarm
Background result: the computation stated in the remarks of the question (A. Petrunin). For every `n ≥ 1` the explicit
Veronese map `x ↦ sqrt((n+1)/n) (x xᵀ - I/(n+1))`, with values in the unit sphere of the `(n+1) × (n+1)` real matrices with
the Euclidean norm, induces a smooth embedding of `ℝPⁿ`, and its normal curvature in the unit sphere equals
`sqrt((n-1)/(n+1))` at every point and in every direction. The question itself, whether every smooth embedding of `ℝPⁿ` in
a sphere has normal curvature at least this value somewhere, is not answered here.
-/

namespace OMA.S_mo_445819_c2

open Metric

/-- `ℝᵐ` with the Euclidean norm. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The `m × m` real matrices with the Euclidean (Frobenius) norm. -/
abbrev Mat (m : ℕ) := EuclideanSpace ℝ (Fin m × Fin m)

/-- The Veronese map `x ↦ sqrt((n+1)/n) (x xᵀ - I/(n+1))`. -/
noncomputable def veronese (n : ℕ) (x : E (n + 1)) : Mat (n + 1) :=
  WithLp.toLp 2 fun p => Real.sqrt ((n + 1) / n) * (x p.1 * x p.2 - if p.1 = p.2 then 1 / (n + 1 : ℝ) else 0)

/-- `f` restricted to the unit sphere induces a smooth embedding of `ℝPⁿ` in the unit sphere of `F`: it is smooth, has
unit values, identifies exactly the antipodal points, and its derivative is injective on tangent spaces. -/
def IsRPEmbedding {n : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E (n + 1) → F) : Prop :=
  ContDiff ℝ ⊤ f ∧
    (∀ x ∈ sphere (0 : E (n + 1)) 1, ‖f x‖ = 1) ∧
    (∀ x ∈ sphere (0 : E (n + 1)) 1, ∀ y ∈ sphere (0 : E (n + 1)) 1, f x = f y ↔ y = x ∨ y = -x) ∧
    (∀ x ∈ sphere (0 : E (n + 1)) 1, ∀ v : E (n + 1), inner ℝ x v = 0 → fderiv ℝ f x v = 0 → v = 0)

/-- The span of the tangent space of the image at `f x` and of the position vector `f x`. Its orthogonal complement is
the normal space of the image inside the unit sphere. -/
noncomputable def K {n : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E (n + 1) → F)
    (x : E (n + 1)) : Submodule ℝ F :=
  Submodule.span ℝ ((fderiv ℝ f x) '' {v | inner ℝ x v = 0} ∪ {f x})

/-- The image of the great circle through `x` with direction `v`. -/
noncomputable def γ {n : ℕ} {F : Type} (f : E (n + 1) → F) (x v : E (n + 1)) : ℝ → F :=
  fun t => f (Real.cos t • x + Real.sin t • v)

/-- The normal curvature, inside the unit sphere, of the image at `f x` in the direction `γ'(0)`: the length of the
component of `γ''(0)` orthogonal to `K`, divided by `‖γ'(0)‖²`. -/
noncomputable def normalCurvature {n : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E (n + 1) → F) (x v : E (n + 1)) : ℝ :=
  infDist (deriv (deriv (γ f x v)) 0) (K f x : Set F) / ‖deriv (γ f x v) 0‖ ^ 2

theorem main : ∀ n : ℕ, 1 ≤ n →
    IsRPEmbedding (veronese n) ∧
      ∀ x v : E (n + 1), ‖x‖ = 1 → ‖v‖ = 1 → inner ℝ x v = 0 →
        normalCurvature (veronese n) x v = Real.sqrt (((n : ℝ) - 1) / (n + 1)) := by sorry

end OMA.S_mo_445819_c2
