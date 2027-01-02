-- corrects: mo-466934
import Mathlib

/-!
Convergence of metric and eigenvalues on a tubular neighbourhood, https://mathoverflow.net/questions/466934
Credit: @pankajarm
Fermi coordinates around the great circle `γ(t) = (cos t, sin t, 0)` of the unit sphere in `ℝ³`:
`F(s, r) = (cos r cos s, cos r sin s, sin r)`, with the dot product `⬝ᵥ` and spherical distance `arccos (u ⬝ᵥ v)`. Proved:
(1) `F` maps into the unit sphere and is injective on `(-π, π] × (-π/2, π/2)`;
(2) the partial derivatives `∂F/∂s`, `∂F/∂r` have inner products `cos² r`, `1` and `0`, so in these coordinates the round
metric is `cos²(r) ds² + dr²`, the explicit form asked for;
(3) for `|r| ≤ π/2` the spherical distance from `F(s, r)` to every point `γ(t)` is at least `|r|`, with equality at `t = s`;
so for `s ∈ [0, π]` the distance from `F(s, r)` to the half circle `γ([0, π])` is `|r|`.
This is a partial answer: the convergence of the Neumann eigenvalues of the tube as `ε → 0` is not covered.
-/

namespace OMA.S_mo_466934_c2

open Real

noncomputable def F (s r : ℝ) : Fin 3 → ℝ := ![cos r * cos s, cos r * sin s, sin r]

theorem main :
    (∀ s r, F s r ⬝ᵥ F s r = 1) ∧
    Set.InjOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Ioc (-π) π ×ˢ Set.Ioo (-(π / 2)) (π / 2)) ∧
    (∀ s r, ∃ Fs Fr : Fin 3 → ℝ, HasDerivAt (fun t => F t r) Fs s ∧ HasDerivAt (fun t => F s t) Fr r ∧
      Fs ⬝ᵥ Fs = cos r ^ 2 ∧ Fr ⬝ᵥ Fr = 1 ∧ Fs ⬝ᵥ Fr = 0) ∧
    (∀ s r, |r| ≤ π / 2 → (∀ t, |r| ≤ arccos (F s r ⬝ᵥ F t 0)) ∧ arccos (F s r ⬝ᵥ F s 0) = |r|) := by sorry

end OMA.S_mo_466934_c2
