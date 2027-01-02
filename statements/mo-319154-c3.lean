-- corrects: mo-319154-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/319154

The source asks how, in a parabolic PDE energy estimate in W^{s,q}(ℝ²) with
s > 1 and q > 2, to use the dissipation term ‖∇(|Λ^s u|^{q/2})‖_{L²(ℝ²)}² to
absorb the term ‖∇(Λ^s u)‖_{L²(ℝ²)}², as works when q = 2 (in H^s).

In mo-319154-c2, absorption was formalized only as a direct homogeneous bound
‖∇(Λ^s u)‖_{L²}² ≤ C ‖∇(|Λ^s u|^{q/2})‖_{L²}² with no lower-order remainder
term, and the fractional derivative operator special-cased s = 2; disproving
that homogeneous bound via amplitude scaling at (s, q) = (2, 4) did not rule
out absorption with lower-order W^{s,q} or H^s terms, nor did it settle
arbitrary s > 1 and q > 2.

Here we define the homogeneous fractional derivative Λ^s uniformly via its
Fourier multiplier (2π|ξ|)^s on ℂ ≃ ℝ² (with Euclidean inner product and
Lebesgue measure), together with the W^{s,p} norm ‖u‖_{L^p} + ‖Λ^s u‖_{L^p}.
We state the complete universal obstruction: for every s > 1 and every q > 2,
every dissipation coefficient C ≥ 0 (including arbitrarily small multiples),
every additive bound M ∈ ℝ, and every radius δ > 0, there exists a smooth
compactly supported real function u ∈ C_c^∞(ℝ²) whose fractional derivative
Λ^s u and |Λ^s u|^{q/2} are classically differentiable everywhere with all
displayed norms and energies finite, whose W^{s,q}, H^s, and L^∞(Λ^s u) norms
are all at most δ, and yet
  C * ‖∇(|Λ^s u|^{q/2})‖_{L²(ℝ²)}² + M < ‖∇(Λ^s u)‖_{L²(ℝ²)}².
Thus no absorption inequality with any constant multiple of the dissipation
and any locally bounded lower-order remainder in W^{s,q}, H^s, or W^{s,∞}
can hold for any s > 1 and q > 2.
-/
namespace OMA.S_mo_319154_c3

open MeasureTheory
open scoped FourierTransform ContDiff

noncomputable def lambdaS (s : ℝ) (u : ℂ → ℝ) : ℂ → ℝ :=
  fun x => (𝓕⁻ (fun ξ : ℂ =>
    ((2 * Real.pi * ‖ξ‖) ^ s : ℝ) • 𝓕 (fun y => (u y : ℂ)) ξ) x).re

noncomputable def powerAbs (q : ℝ) (v : ℂ → ℝ) : ℂ → ℝ :=
  fun x => |v x| ^ (q / 2)

noncomputable def density (v : ℂ → ℝ) (x : ℂ) : ℝ :=
  ‖fderiv ℝ v x‖ ^ 2

noncomputable def lpNorm (p : ℝ) (v : ℂ → ℝ) : ℝ :=
  (∫ x, |v x| ^ p) ^ (1 / p)

noncomputable def wsNorm (s p : ℝ) (u : ℂ → ℝ) : ℝ :=
  lpNorm p u + lpNorm p (lambdaS s u)

theorem main :
    ∀ s q : ℝ, 1 < s → 2 < q →
    ∀ C M δ : ℝ, 0 ≤ C → 0 < δ →
    ∃ u : ℂ → ℝ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      Differentiable ℝ (lambdaS s u) ∧
      Differentiable ℝ (powerAbs q (lambdaS s u)) ∧
      Integrable (fun x => |u x| ^ q) ∧
      Integrable (fun x => |lambdaS s u x| ^ q) ∧
      Integrable (fun x => |u x| ^ 2) ∧
      Integrable (fun x => |lambdaS s u x| ^ 2) ∧
      Integrable (density (lambdaS s u)) ∧
      Integrable (density (powerAbs q (lambdaS s u))) ∧
      wsNorm s q u ≤ δ ∧
      wsNorm s 2 u ≤ δ ∧
      (∀ x, |lambdaS s u x| ≤ δ) ∧
      C * (∫ x, density (powerAbs q (lambdaS s u)) x) + M <
        ∫ x, density (lambdaS s u) x := by
  sorry

end OMA.S_mo_319154_c3
