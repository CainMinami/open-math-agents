-- corrects: arxiv-2611.25844
import Mathlib

/-!
# The interval's local spectral body: exact zeros of its Fourier transform and orthonormal exponentials

Source: https://arxiv.org/abs/2611.25844 (Xinpeng Huang, 2026), Section 7.2
Credit: @pankajarm

For `K = [-1, 1]` and an interior point `x`, the paper's local spectral body is the interval
`A_x = [-r, r]` with `r = radius x = 1 / sqrt (1 - x ^ 2)` (the definition of `radius` is the parent
edition's, word for word), and `ft x z` is the Fourier transform of the uniform probability measure on `A_x`.
The paper ties asymptotically isometric polynomial sampling at `x` to exponential orthonormal bases of
`L²(A_x)`.

Background result in dimension one. `main` proves: (1) `ft x z = 0` exactly when `z = k π / r` for a
nonzero integer `k`; (2) the exponentials `e_k(ξ) = exp (i k π ξ / r)`, `k ∈ ℤ`, are orthonormal in
`L²(A_x)` for the normalized Lebesgue measure `dξ / (2 r)`. Completeness of this system (that it is a
basis), the paper's sampling theorems and the higher-dimensional cases are not covered.

Earlier edition. The edition arxiv-2611.25844 (flag of 2026-12-13, citing PR 210700) states only that
`ft x z` is `sinc (z r)`, the paper's equation (31), which the flag calls a routine calculus identity; the
proof file reuses that edition's merged proof for this step, with credit. What is new is (1) and (2).
Earlier work: that `(π / r) ℤ` is a spectrum of `[-r, r]` is classical Fourier analysis; no earlier Lean
statement of (1) or (2) for this problem found.
-/

namespace OMA.S_arxiv_2611_25844_c2

/-- Radius of the Baran co-ball of `[-1, 1]` at `x` (as in the parent edition). -/
noncomputable def radius (x : ℝ) : ℝ := 1 / Real.sqrt (1 - x ^ 2)

/-- Fourier transform of the uniform probability measure on `[-radius x, radius x]`. -/
noncomputable def ft (x z : ℝ) : ℂ :=
  (∫ ξ in -radius x..radius x, Complex.exp ((z * ξ : ℝ) * Complex.I)) / (2 * (radius x : ℂ))

/-- The exponential `ξ ↦ exp (i k π ξ / radius x)`. -/
noncomputable def expo (x : ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  Complex.exp (((k : ℝ) * Real.pi / radius x * ξ : ℝ) * Complex.I)

theorem main : ∀ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 →
    (∀ z : ℝ, ft x z = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ z = (k : ℝ) * Real.pi / radius x) ∧
    (∀ k l : ℤ,
      (∫ ξ in -radius x..radius x, expo x k ξ * (starRingEnd ℂ) (expo x l ξ)) / (2 * (radius x : ℂ)) =
        if k = l then 1 else 0) := by sorry

end OMA.S_arxiv_2611_25844_c2
