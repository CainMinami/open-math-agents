-- corrects: arxiv-2503.11847
import Mathlib

/-!
A spiral bicycle track that can be traced by a unicycle (S. Wagon), https://arxiv.org/abs/2503.11847

Conjecture 1 of the paper: let F₁(t) = √(t/(2π)) in polar coordinates and let F_n be the rear track of a unit-length
bicycle with front track F_{n-1} and initial value (1, 0), parametrized by polar angle t ≥ 2π. Then (a) F_n converges
uniformly to a smooth curve, (b) the limit is a unibike curve, (c) it is a spiral with increasing radius.

Partial answer, a reduction: part (b) follows from a C¹ form of part (a). `main` says: if F_n converges to G uniformly on
[2π, ∞), G is differentiable with nonvanishing derivative, and F_n'(t) → G'(t) for every t ≥ 2π, then G is a unibike
curve: the end of the unit tangent vector at every point of G lies on G, and G is not contained in a straight line.
Moreover t is a polar angle of G(t), and |G(t)| → ∞.
The convergence itself (part (a), which includes the existence of the limit) is assumed and not proved, and the
monotonicity of |G| in (c) is not covered, so the conjecture stays open.
We did not check whether this reduction is in the literature.

Model: the plane is ℂ; `F 0` here is the paper's F₁. The rear-track relation says that the point B(t) + B'(t)/|B'(t)| is
the front wheel's position A(φ(t)) for a continuous nondecreasing φ → ∞, which is the rear-wheel equation after
reparametrization.
The parent only stated a formula for the radius of the front track of the square-root spiral.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2503_11847_c2

open Filter Topology Set Real

/-- The polar square-root spiral `r = √(t/(2π))`. -/
noncomputable def spiral (t : ℝ) : ℂ := (√(t / (2 * π)) : ℂ) * Complex.exp (t * Complex.I)

/-- The end of the unit tangent vector at the point `z` of a curve with derivative `v` there. -/
noncomputable def frontPoint (z v : ℂ) : ℂ := z + (‖v‖⁻¹ : ℝ) • v

/-- `B`, with derivative `B'`, is the rear track on `[2π, ∞)` for the front track `A`, starting at `(1, 0)`. -/
structure IsRearTrack (A B B' : ℝ → ℂ) : Prop where
  hasDeriv : ∀ t ∈ Ici (2 * π), HasDerivWithinAt B (B' t) (Ici (2 * π)) t
  deriv_ne : ∀ t ∈ Ici (2 * π), B' t ≠ 0
  start : B (2 * π) = 1
  front : ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici (2 * π)) ∧ MonotoneOn φ (Ici (2 * π)) ∧ Tendsto φ atTop atTop ∧
    ∀ t ∈ Ici (2 * π), φ t ∈ Ici (2 * π) ∧ A (φ t) = frontPoint (B t) (B' t)

/-- `C`, with derivative `C'`, is a unibike curve on `[2π, ∞)`. -/
def IsUnibike (C C' : ℝ → ℂ) : Prop :=
  (∀ t ∈ Ici (2 * π), HasDerivWithinAt C (C' t) (Ici (2 * π)) t ∧ C' t ≠ 0 ∧
    frontPoint (C t) (C' t) ∈ C '' Ici (2 * π)) ∧ ¬ Collinear ℝ (C '' Ici (2 * π))

theorem main : ∀ (F F' : ℕ → ℝ → ℂ) (G G' : ℝ → ℂ),
    (∀ t ∈ Ici (2 * π), F 0 t = spiral t) →
    (∀ n, IsRearTrack (F n) (F (n + 1)) (F' (n + 1))) →
    (∀ n, ∀ t ∈ Ici (2 * π), F n t = ‖F n t‖ * Complex.exp (t * Complex.I)) →
    TendstoUniformlyOn F G atTop (Ici (2 * π)) →
    (∀ t ∈ Ici (2 * π), HasDerivWithinAt G (G' t) (Ici (2 * π)) t ∧ G' t ≠ 0 ∧
      Tendsto (fun n => F' n t) atTop (𝓝 (G' t))) →
    IsUnibike G G' ∧ (∀ t ∈ Ici (2 * π), G t = ‖G t‖ * Complex.exp (t * Complex.I)) ∧
      Tendsto (fun t => ‖G t‖) atTop atTop := by sorry

end OMA.S_arxiv_2503_11847_c2
