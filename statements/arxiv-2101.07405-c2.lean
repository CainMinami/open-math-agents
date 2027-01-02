-- corrects: arxiv-2101.07405
import Mathlib

/-!
# Structure of the stationary solutions of the exogenous chemotaxis system (1.6)

Source: https://arxiv.org/abs/2101.07405
Credit: @pankajarm; Guangyi Hong and Zhi-an Wang, who study the system
`u_t = u_xx - (u v_x)_x`, `v_t = D v_xx - u v` on `(0,1)` with zero flux for `u` and
`v(0) = v(1) = v_*`, and its stationary problem (1.6).

Partial answer about the stationary problem (1.6). Let `D > 0`, `v_* ≥ 0`, let `u > 0` and `v ≥ 0`
on `[0,1]`, with derivatives `u'`, `v'`, `v''`, such that the flux `u' - u v'` has derivative `0`
(the first equation), vanishes at `x = 0`, `D v'' = u v`, `v(0) = v(1) = v_*` and `∫_0^1 u = M`.
We prove: `u(x) = u(0) exp(v(x) - v_*)` on `[0,1]`, `v ≤ v_*` and `u ≤ u(0)` there,
`u(1) = u(0)`, and `M ≤ u(0)`, so the cell density peaks at the boundary.
Existence and uniqueness of the stationary solution, and the global existence and exponential
stability for the time dependent problem proved in the paper, are not covered.
-/

namespace OMA.S_arxiv_2101_07405_c2

/-- The closed unit interval. -/
abbrev I : Set ℝ := Set.Icc 0 1

theorem main :
    ∀ (D vs M : ℝ) (u u' v v' v'' : ℝ → ℝ),
      0 < D → 0 ≤ vs →
      (∀ x ∈ I, 0 < u x ∧ 0 ≤ v x) →
      (∀ x ∈ I, HasDerivAt u (u' x) x) →
      (∀ x ∈ I, HasDerivAt v (v' x) x) →
      (∀ x ∈ I, HasDerivAt v' (v'' x) x) →
      (∀ x ∈ I, HasDerivAt (fun y => u' y - u y * v' y) 0 x) →
      u' 0 - u 0 * v' 0 = 0 →
      (∀ x ∈ I, D * v'' x = u x * v x) →
      v 0 = vs → v 1 = vs →
      ∫ x in (0 : ℝ)..1, u x = M →
      (∀ x ∈ I, u x = u 0 * Real.exp (v x - vs) ∧ v x ≤ vs ∧ u x ≤ u 0) ∧
      u 1 = u 0 ∧ M ≤ u 0 := by
  sorry

end OMA.S_arxiv_2101_07405_c2
