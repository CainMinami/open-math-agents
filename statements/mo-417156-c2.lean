-- corrects: mo-417156
import Mathlib

/-!
Distance and initial velocity of the shortest path along a smooth curve in a manifold
https://mathoverflow.net/questions/417156
Credit: @pankajarm
This is a partial answer: yes at every t₀ where γ(t₀) is not conjugate to p along the shortest geodesic, with formulas.
M is a smooth manifold with its distance, E is T_pM with the inner product g_p, and Exp is the exponential map at p,
defined on all of T_pM (M complete). It enters only through continuity, smoothness at w(t₀), and the hypothesis that for
each t in [0,1] there is exactly one w(t) in T_pM with Exp(w(t)) = γ(t) and |w(t)| = d(p, γ(t)) (the unique shortest
geodesic). With r = d(p, γ(t)), v = w/r and w' = (D Exp at w(t₀))⁻¹ γ'(t₀) the theorem proves, without assuming
continuity of w: w is differentiable at t₀ with derivative w', d(p, γ(t)) has derivative ⟨v, w'⟩, and
v' = (w' - ⟨v, w'⟩ v) / r. Mathlib has no Riemannian exponential map, so its properties are hypotheses on Exp. Points
γ(t₀) conjugate to p are not covered.
-/

namespace OMA.S_mo_417156_c2

open scoped Manifold ContDiff InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Type} [MetricSpace M] [ChartedSpace E M]

/-- The differential of `Exp : T_pM → M` at `w`; tangent spaces of `M` are copies of `E`. -/
noncomputable def dExp (Exp : E → M) (w : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Exp w

/-- The velocity `γ'(t)`. -/
noncomputable def velocity (γ : ℝ → M) (t : ℝ) : E := (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t : ℝ →L[ℝ] E) 1

/-- `w` is the only vector with `Exp w = q` and length `d(p, q)`. -/
def IsUniqueShortest (Exp : E → M) (p q : M) (w : E) : Prop :=
  (Exp w = q ∧ ‖w‖ = dist p q) ∧ ∀ u, Exp u = q → ‖u‖ = dist p q → u = w

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (p : M) (Exp : E → M) (γ : ℝ → M) (w : ℝ → E) (t₀ : ℝ), t₀ ∈ Set.Icc (0 : ℝ) 1 →
    Continuous Exp → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ p) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUniqueShortest Exp p (γ t) (w t)) →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Exp (w t₀) →
    Function.Bijective (dExp Exp (w t₀)) →
    ∃! w' : E, dExp Exp (w t₀) w' = velocity γ t₀ ∧
      HasDerivWithinAt w w' (Set.Icc 0 1) t₀ ∧
      HasDerivWithinAt (fun t => dist p (γ t)) ⟪(dist p (γ t₀))⁻¹ • w t₀, w'⟫_ℝ (Set.Icc 0 1) t₀ ∧
      HasDerivWithinAt (fun t => (dist p (γ t))⁻¹ • w t)
        ((dist p (γ t₀))⁻¹ • (w' - ⟪(dist p (γ t₀))⁻¹ • w t₀, w'⟫_ℝ • ((dist p (γ t₀))⁻¹ • w t₀)))
        (Set.Icc 0 1) t₀ := by sorry

end OMA.S_mo_417156_c2
