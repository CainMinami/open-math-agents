-- corrects: mo-202294
import Mathlib

/-!
MathOverflow 202294. We allow complex boundary values and complex solutions.
We use the mean-value formulation of the hyperbolic Laplace equation.
On the hyperbolic plane, in geodesic polar coordinates about any point,
the Laplacian is ∂ᵣ² + coth(r) ∂ᵣ + sinh(r)⁻² ∂θ². Thus for a classical
harmonic function the circular mean M satisfies (sinh(r) M'(r))' = 0.
Regularity at the center gives M(r) = M(0), and integrating with radial
weight sinh(r) gives precisely the ball identity below.

We disprove the general proposal already for unnormalized continuous
induction from the trivial character. No equivariance of the embedding
or restriction at infinity is needed for the obstruction.
-/
namespace OMA.S_mo_202294_c2
open MeasureTheory Filter
open scoped Topology UpperHalfPlane
abbrev G := GL (Fin 2) ℝ
/-- Continuous induced functions for the trivial character: left invariant under the upper triangular subgroup. -/
def induced : Submodule ℂ C(G, ℂ) where
  carrier := {F | ∀ b : G, (b.val 1 0 = 0) → ∀ g, F (b*g) = F g}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg b hb a; change f (b*a) + g (b*a) = f a + g a; rw [hf b hb, hg b hb]
  smul_mem' := by intro c f hf b hb a; change c • f (b*a) = c • f a; rw [hf b hb]

/-- Hyperbolic harmonicity in mean-value form, with continuous trace at finite points. -/
def dirichlet (f : ℝ → ℂ) (u : ℍ → ℂ) : Prop :=
  Continuous u ∧
  (∀ z : ℍ, ∀ r : ℝ, 0 < r → u z = ⨍ w in Metric.ball z r, u w ∂volume) ∧
  ∀ x : ℝ, Tendsto u (comap UpperHalfPlane.coe (𝓝 (x : ℂ))) (𝓝 (f x))

theorem main : ¬ ∃ T : induced →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℍ),
    Function.Injective T ∧ ∀ v, ∃ (f : ℝ → ℂ) (u : ℍ → ℂ), dirichlet f u ∧
      ∀ᵐ z : ℍ, T v z = u z := by sorry

end OMA.S_mo_202294_c2
