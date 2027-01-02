-- corrects: mo-307230
import Mathlib

/-!
# Does metric projection preserve the weak p-Laplace equation?

Source https://mathoverflow.net/questions/307230

We ask the universal assertion already in dimension one, where it fails.
The domains are arbitrary bounded open subsets of the line. We use the
Dirichlet norm ‖u'‖ₚ, as in the energy inner product for p = 2.

In one dimension the continuous zero extension of a zero-trace Sobolev
function is the indefinite integral of its extended weak derivative.
The primitive must vanish on the entire complement, including isolated
boundary points. The L¹, zero integral and a.e. support conditions on the
derivative are recorded explicitly. Functions and their derivatives are
extended by zero so that testing on the smaller domain restricts the datum.

The datum in W^{-1,q} (with dual exponent q = p/(p-1)) is represented
by g ∈ L^q(ℝ) acting by z ↦ ∫ g z'. This is f = -g' in distributions.
Such fluxes represent the full dual by Hahn–Banach applied to the
isometric derivative embedding followed by Lᵖ duality.
-/

open MeasureTheory Set
namespace OMA.S_mo_307230_c2

def ZeroTrace (D : Set ℝ) (p : ℝ) (u du : ℝ → ℝ) : Prop :=
  MemLp du (ENNReal.ofReal p) volume ∧ Integrable du ∧
  (∫ x, du x) = 0 ∧ (∀ᵐ x, x ∉ D → du x = 0) ∧
  (∀ x, u x = ∫ t in Iic x, du t) ∧ (∀ x ∉ D, u x = 0)

def WeakSolution (D : Set ℝ) (p : ℝ) (g u du : ℝ → ℝ) : Prop :=
  ZeroTrace D p u du ∧
  ∀ z dz, ZeroTrace D p z dz →
    (∫ x, |du x| ^ (p - 2) * du x * dz x) = ∫ x, g x * dz x

def IsProjection (Ω : Set ℝ) (p : ℝ) (du v dv : ℝ → ℝ) : Prop :=
  ZeroTrace Ω p v dv ∧
  ∀ w dw, ZeroTrace Ω p w dw →
    (∫ x, |du x - dv x| ^ p) ≤ ∫ x, |du x - dw x| ^ p

theorem main : ∀ (D Ω : Set ℝ), IsOpen D → Bornology.IsBounded D →
    IsOpen Ω → Ω ⊆ D → ∀ (p : ℝ), 1 < p → ∀ (g u du v dv : ℝ → ℝ),
    MemLp g (ENNReal.ofReal (p / (p - 1))) volume →
    WeakSolution D p g u du → IsProjection Ω p du v dv →
    WeakSolution Ω p g v dv := by sorry

end OMA.S_mo_307230_c2
