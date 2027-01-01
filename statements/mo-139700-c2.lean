-- corrects: mo-139700
import Mathlib

/-!
# Finding all local maximum points of a function?
Source: https://mathoverflow.net/questions/139700, asked by Mohammad Khosravi.

For `θ = (θ_1, …, θ_n)` in the `n`-torus `T^n`, let `P(θ) = ∑_{i<j} (1 + cos(θ_i - θ_j))^2`.
The question asks: what are the local maximum points of `P`? The asker already knows that the
constant points `(θ, θ, …, θ)` are global maxima and asks about the local maximum points.

The earlier statement mo-139700 formalized only the global-maximum fact, not the local maxima.

Here `main` gives the complete answer for every `n` and every point `θ` of the torus:
`θ` is a local maximum point of `P` exactly when `θ_1 = θ_2 = ⋯ = θ_n`. In particular there are
no other local maxima (for example, the critical points with all `θ_i - θ_j ∈ πℤ` but not all
equal are not local maxima). The torus `T^n` is `Fin n → Real.Angle`, where `Real.Angle` is
`ℝ / 2πℤ` with its quotient topology and `Real.Angle.cos` is the cosine on it; the sum over
`i < j` is the sum over `i` and then over the `j` with `i < j`. "Local maximum point" is the
usual notion `IsLocalMax` (`P(θ') ≤ P(θ)` for all `θ'` near `θ`). `P` is invariant under
rotating all angles, so for `n ≥ 1` no point is a strict local maximum and the usual weak
notion is the only one with a non-empty answer. For `n ≤ 1` both sides hold at every point.
Prior work: the single MO answer (Mahdi Khosravi) computes the gradient and lists the
critical points `θ_i - θ_j ∈ πℤ`; comments by Dima Pasechnik (global maxima at every constant
point), Theo Johnson-Freyd and Yemon Choi. No published treatment of this exact question found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_139700_c2

/-- The function `P(θ) = ∑_{i<j} (1 + cos(θ_i - θ_j))^2` on the `n`-torus, with the torus
modelled as `Fin n → Real.Angle`. -/
noncomputable def P (n : ℕ) (θ : Fin n → Real.Angle) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (1 + Real.Angle.cos (θ i - θ j)) ^ 2

/-- For every `n` and every point `θ` of the `n`-torus, `θ` is a local maximum point of `P`
if and only if all its coordinates are equal: `θ_1 = θ_2 = ⋯ = θ_n`. -/
theorem main : ∀ (n : ℕ) (θ : Fin n → Real.Angle),
    IsLocalMax (P n) θ ↔ ∀ i j : Fin n, θ i = θ j := by
  sorry

end OMA.S_mo_139700_c2
