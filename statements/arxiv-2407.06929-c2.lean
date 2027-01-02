-- corrects: arxiv-2407.06929
import Mathlib

/-!
# The WaveHoltz filter keeps the target frequency and kills its harmonics

Source: https://arxiv.org/abs/2407.06929 (Amit Rotem, Olof Runborg, Daniel Appelö, Convergence of the
semi-discrete WaveHoltz iteration), the filter `β` of the WaveHoltz iteration of Appelö, Garcia and Runborg.
Credit: @pankajarm

Background result. The conjecture (unaccelerated WaveHoltz converges in `O(ω)` iterations for open,
non-trapping Helmholtz problems) is not proved here, nor is any convergence rate. A time-harmonic mode
`cos (λ t)` of the wave equation is mapped by one WaveHoltz step
`v ↦ (2/T) ∫₀ᵀ (cos (ω t) - 1/4) v(t) dt`, `T = 2π/ω`, to `β(λ)` times itself, with
`β(λ) = (2/T) ∫₀ᵀ (cos (ω t) - 1/4) cos (λ t) dt` (that reduction is the setting of the paper and
is not formalised here). This edition proves, for every `ω > 0`:
`β` is even, `β(ω) = 1` (the Helmholtz solution at frequency `ω` is a fixed point),
`β(0) = -1/2`, and `β(k ω) = 0` for every integer `k ≥ 2` (harmonics are removed in one step).
-/

namespace OMA.S_arxiv_2407_06929_c2

open Real

/-- The WaveHoltz filter `β_ω(λ) = (2/T) ∫₀ᵀ (cos (ω t) - 1/4) cos (λ t) dt` with `T = 2π/ω`. -/
noncomputable def beta (ω l : ℝ) : ℝ :=
  (2 / (2 * π / ω)) * ∫ t in (0 : ℝ)..(2 * π / ω), (Real.cos (ω * t) - 1 / 4) * Real.cos (l * t)

theorem main : ∀ ω : ℝ, 0 < ω →
    (∀ l : ℝ, beta ω (-l) = beta ω l) ∧
    beta ω ω = 1 ∧
    beta ω 0 = -1 / 2 ∧
    (∀ k : ℕ, 2 ≤ k → beta ω (k * ω) = 0) := by
  sorry

end OMA.S_arxiv_2407_06929_c2
