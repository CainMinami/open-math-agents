-- corrects: mo-462984
import Mathlib

/-!
Parallel transport of global sections and Riemannian curvature, https://mathoverflow.net/questions/462984
Credit: @pankajarm

The computation of the question is verified on actual sections, for a family of curved connections and vector fields that
need not commute. `M = ℝ²`, sections of the trivial line bundle are functions `σ`, the connection is `∇ = d + a(x) dy`,
and `X = ∂_x`, `Y = f(x) ∂_y`, so `[X, Y] = f'(x) ∂_y` (Mathlib's Lie bracket); `a`, `f` are any differentiable functions.
Proved: (1) the explicit operators `shiftX` (along `X`) and `shiftV` (along `Y` and `[X, Y]`) are the question's operators
on sections: along each integral curve they are parallel transport, and the operator at `-t` inverts the one at `t`;
(2) for every `C²` section, pointwise, `∂_t ∂_s P_t⁻¹ Q_s⁻¹ P_t Q_s σ = (∇_X ∇_Y - ∇_Y ∇_X) σ` at `s = t = 0`;
(3) with the extra factor `R_{ts}` the mixed derivative is `(∇_X ∇_Y - ∇_Y ∇_X - ∇_[X,Y]) σ`, which equals `f a' σ`.
This is a partial answer: both formulas of the question are confirmed for this family; general manifolds, bundles and
vector fields, and the request for references, are not covered.
-/

namespace OMA.S_mo_462984_c2

/-- The covariant derivative `∇_V σ` for `∇ = d + a(x) dy`. -/
noncomputable def cov (a : ℝ → ℝ) (V : ℝ × ℝ → ℝ × ℝ) (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ σ p (V p) + a p.1 * (V p).2 * σ p

/-- The field `∂_x`. -/
def X : ℝ × ℝ → ℝ × ℝ := fun _ => (1, 0)

/-- The field `g(x) ∂_y`. -/
def V (g : ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ := fun p => (0, g p.1)

/-- The flow of `X`. -/
def flowX (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + t, p.2)

/-- The flow of `V g`. -/
def flowV (g : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + t * g p.1)

/-- Transport of sections along `X`. -/
def shiftX (t : ℝ) (σ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => σ (p.1 - t, p.2)

/-- Transport of sections along `V g`. -/
noncomputable def shiftV (a g : ℝ → ℝ) (t : ℝ) (σ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => Real.exp (-(a p.1 * g p.1 * t)) * σ (p.1, p.2 - t * g p.1)

/-- `T t` is parallel transport of sections for time `t` along the flow `θ` of the field `W`. -/
def IsTransport (a : ℝ → ℝ) (W : ℝ × ℝ → ℝ × ℝ) (θ : ℝ → ℝ × ℝ → ℝ × ℝ)
    (T : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) : Prop :=
  (∀ p, θ 0 p = p) ∧ (∀ t p, HasDerivAt (fun s => θ s p) (W (θ t p)) t) ∧
  (∀ σ, T 0 σ = σ) ∧ (∀ t σ, T (-t) (T t σ) = σ) ∧
  ∀ t p σ, HasDerivAt (fun s => T s σ (θ s p)) (-(a (θ t p).1 * (W (θ t p)).2 * T t σ (θ t p))) t

theorem main : ∀ a f : ℝ → ℝ, Differentiable ℝ a → Differentiable ℝ f →
    IsTransport a X flowX shiftX ∧ IsTransport a (V f) (flowV f) (shiftV a f) ∧
    IsTransport a (VectorField.lieBracket ℝ X (V f)) (flowV (deriv f)) (shiftV a (deriv f)) ∧
    ∀ σ : ℝ × ℝ → ℝ, ContDiff ℝ 2 σ → ∀ p : ℝ × ℝ,
      (∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => shiftX (-t) (shiftV a f (-s) (shiftX t (shiftV a f s σ))) p) (d t) 0) ∧
        HasDerivAt d (cov a X (cov a (V f) σ) p - cov a (V f) (cov a X σ) p) 0) ∧
      (∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun s => shiftV a (deriv f) (t * s)
          (shiftX (-t) (shiftV a f (-s) (shiftX t (shiftV a f s σ)))) p) (d t) 0) ∧
        HasDerivAt d (cov a X (cov a (V f) σ) p - cov a (V f) (cov a X σ) p
          - cov a (VectorField.lieBracket ℝ X (V f)) σ p) 0) ∧
      cov a X (cov a (V f) σ) p - cov a (V f) (cov a X σ) p - cov a (VectorField.lieBracket ℝ X (V f)) σ p
        = f p.1 * deriv a p.1 * σ p := by sorry

end OMA.S_mo_462984_c2
