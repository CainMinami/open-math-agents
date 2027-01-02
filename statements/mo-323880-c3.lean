-- corrects: mo-323880-c2
import Mathlib

/-!
# Necessary and sufficient compatibility conditions for C³ wave equation solutions

Source: https://mathoverflow.net/questions/323880

Fixes `mo-323880-c2`: the previous edition proved only a restrictive sufficient
condition requiring global odd symmetry of `p` and `q` about `0` and `1` and a
finite spatial sine expansion for `f` (excluding general smooth compatible data
such as non-finite spectra or `f (0, 0) = -E * p''(0) ≠ 0`).

Here we characterize exactly when the Dirichlet initial-boundary value problem
`ρ * u_tt - E * u_xx = f` on `[0, 1] × [0, T]` with `u(0, t) = u(1, t) = 0`,
`u(x, 0) = p(x)`, `u_t(x, 0) = q(x)`, smooth data `p, q ∈ C^∞([0, 1])`,
`f ∈ C^∞([0, 1] × [0, T])`, and `p(0) = p(1) = 0` admits a jointly `C³`
solution `u ∈ C³([0, 1] × [0, T])`: this holds if and only if at each endpoint
`a ∈ {0, 1}` we have `q(a) = 0`, `E * p''(a) + f(a, 0) = 0`, and
`E * q''(a) + f_t(a, 0) = 0`.
-/
namespace OMA.S_mo_323880_c3
open scoped ContDiff

theorem main : ∀ (ρ E T : ℝ), 0 < ρ → 0 < E → 0 < T →
    ∀ (p q : ℝ → ℝ) (f : ℝ × ℝ → ℝ),
    ContDiffOn ℝ ∞ p (Set.Icc 0 1) →
    ContDiffOn ℝ ∞ q (Set.Icc 0 1) →
    ContDiffOn ℝ ∞ f (Set.Icc 0 1 ×ˢ Set.Icc 0 T) →
    p 0 = 0 → p 1 = 0 →
    ((∃ u : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 3 u (Set.Icc 0 1 ×ˢ Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, u (0, t) = 0 ∧ u (1, t) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 0) = p x ∧
        derivWithin (fun t => u (x, t)) (Set.Icc 0 T) 0 = q x) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
        ρ * deriv (deriv (fun r => u (x, r))) t -
        E * deriv (deriv (fun y => u (y, t))) x = f (x, t)) ↔
    (∀ a : ℝ, a = 0 ∨ a = 1 →
      q a = 0 ∧
      E * derivWithin (derivWithin p (Set.Icc 0 1)) (Set.Icc 0 1) a + f (a, 0) = 0 ∧
      E * derivWithin (derivWithin q (Set.Icc 0 1)) (Set.Icc 0 1) a +
        derivWithin (fun t => f (a, t)) (Set.Icc 0 T) 0 = 0)) := by
  sorry

end OMA.S_mo_323880_c3
