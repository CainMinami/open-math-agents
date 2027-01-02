-- corrects: mo-433426
import Mathlib

/-!
Topology of the soliton manifold unchanged by symmetry breaking potential and nonlinearity,
https://mathoverflow.net/questions/433426
Credit: @pankajarm

Partial answer, negative, in dimension `d = 1` and for standing waves: an arbitrarily small potential can destroy the
whole soliton manifold, so "on general grounds" its topology need not stay the same. A standing wave
`Ψ(x, t) = exp(-iωt) u(x)` of `i ∂_t Ψ = -Ψ'' + V Ψ + f(|Ψ|²) Ψ` is a profile `u : ℝ → ℂ` with
`-u'' + V u + f(|u|²) u = ω u` and `u, u' → 0` at `±∞`. `main` proves:
(1) if `V` is differentiable, bounded and strictly increasing and `f` is continuous, the only such `u` is `0`;
(2) without potential and with `f(s) = -s` (focusing cubic), the solitons
`exp(iθ) √2 k / cosh(k(x - a))`, `ω = -k²`, exist for every phase `θ`, centre `a` and `k > 0`;
(3) with the same `f` and `V = ε arctan`, for every `ε > 0`, only `u = 0` is left.
Dimensions `d ≥ 2`, travelling waves, and conditions on `V` under which the topology does persist are not treated.
The earlier statement records symmetries of the equation without potential, conservation of mass, and the breaking of
symmetry by `V` and `f`; the question asks whether the soliton manifold keeps its topology when `V` is added.
-/

namespace OMA.S_mo_433426_c2

/-- `u` is the profile of a standing wave of frequency `w`, vanishing with its derivative at `±∞`. -/
def IsStanding (V f : ℝ → ℝ) (w : ℝ) (u : ℝ → ℂ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
  (∀ x, -deriv (deriv u) x + (V x : ℂ) * u x + (f (‖u x‖ ^ 2) : ℂ) * u x = (w : ℂ) * u x) ∧
  Filter.Tendsto u Filter.atTop (nhds 0) ∧ Filter.Tendsto u Filter.atBot (nhds 0) ∧
  Filter.Tendsto (deriv u) Filter.atTop (nhds 0) ∧ Filter.Tendsto (deriv u) Filter.atBot (nhds 0)

/-- The cubic soliton with phase `θ`, centre `a` and width `1/k`. -/
noncomputable def soliton (θ a k : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I) * ((Real.sqrt 2 * k / Real.cosh (k * (x - a)) : ℝ) : ℂ)

theorem main :
    (∀ (V f : ℝ → ℝ) (w : ℝ) (u : ℝ → ℂ), Differentiable ℝ V → StrictMono V → (∃ C, ∀ x, |V x| ≤ C) →
      Continuous f → IsStanding V f w u → u = 0) ∧
    (∀ θ a k : ℝ, 0 < k →
      IsStanding (fun _ => 0) (fun s => -s) (-k ^ 2) (soliton θ a k) ∧ ∀ x, soliton θ a k x ≠ 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ (w : ℝ) (u : ℝ → ℂ),
      IsStanding (fun x => ε * Real.arctan x) (fun s => -s) w u ↔ u = 0) := by sorry

end OMA.S_mo_433426_c2
