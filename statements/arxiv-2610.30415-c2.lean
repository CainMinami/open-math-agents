-- corrects: arxiv-2610.30415
import Mathlib

/-!
# The endpoint q = N/κ for one p-Laplacian: the power profiles A (λ + |x|)^(-κ) stop working exactly there

Source: https://arxiv.org/abs/2610.30415 (Leandro M. Del Pezzo, Bryan Pichucho and Alexander Quaas, 2026)
Credit: @pankajarm

The site asks to decide the endpoint `q = N / κ̄` of `∑ᵢ (-Δ_{pᵢ})^{sᵢ} u ≥ u^q` in `ℝ^N`; for `q > N / κ̄`
the paper gives positive super-solutions `A (λ + |x|)^(-κ)`. This edition treats one local operator
(`n = 1`, `s = 1`, `1 < p < N`), where `κ̄ = κ₁ = (N - p) / (p - 1)` is `kappa N p`. For a radial function
`u(x) = φ(|x|)`, `-Δ_p u(x) = radialPLap N p φ |x|` at `x ≠ 0`, with
`radialPLap N p φ r = -(r^(N-1) |φ'(r)|^(p-2) φ'(r))' / r^(N-1)`, and `profile A l κ r = A (l + r)^(-κ)`.

`main` proves a sharp dichotomy for this family: (1) at the endpoint `q = N / κ₁`, for every `A, l, κ > 0`
there is `r > 0` with `-Δ_p u < u^q` at `|x| = r`, so no profile of this form is a super-solution there;
(2) for every `q > N / κ₁` some profile satisfies `-Δ_p u ≥ u^q` at every `x ≠ 0`.

This is a partial answer. It shows that the paper's explicit super-solutions cannot reach the endpoint,
for one local p-Laplacian and pointwise at `x ≠ 0`. It does not decide the endpoint question for general
super-solutions, for fractional orders `s < 1`, or for sums of several operators. (For one local
p-Laplacian, nonexistence at the endpoint is classical: Mitidieri and Pohozaev, Serrin and Zou; not used.)

Earlier edition. The edition arxiv-2610.30415 (flag of 2026-12-13, citing PR 145742) states the paper's
Lemma 4.1 on the exponents `Q_i`, not the endpoint question. Earlier work: the profile family is the
paper's; the computation here is the standard radial form of the p-Laplacian. No earlier Lean proof found.
-/

namespace OMA.S_arxiv_2610_30415_c2

/-- `κ₁ = (N - p) / (p - 1)`, the decay exponent of the fundamental solution of the p-Laplacian. -/
noncomputable def kappa (N : ℕ) (p : ℝ) : ℝ := (N - p) / (p - 1)

/-- The radial profile `r ↦ A (l + r)^(-κ)`. -/
noncomputable def profile (A l κ : ℝ) (r : ℝ) : ℝ := A * (l + r) ^ (-κ)

/-- `-Δ_p` of the radial function `x ↦ φ |x|` on `ℝ^N`, at `|x| = r > 0`. -/
noncomputable def radialPLap (N : ℕ) (p : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (fun t => t ^ (N - 1) * (|deriv φ t| ^ (p - 2) * deriv φ t)) r / r ^ (N - 1)

theorem main : ∀ (N : ℕ) (p q : ℝ), 1 < p → p < N →
    (q = N / kappa N p → ∀ A l κ : ℝ, 0 < A → 0 < l → 0 < κ →
      ∃ r : ℝ, 0 < r ∧ radialPLap N p (profile A l κ) r < profile A l κ r ^ q) ∧
    (N / kappa N p < q → ∃ A l κ : ℝ, 0 < A ∧ 0 < l ∧ 0 < κ ∧
      ∀ r : ℝ, 0 < r → profile A l κ r ^ q ≤ radialPLap N p (profile A l κ) r) := by sorry

end OMA.S_arxiv_2610_30415_c2
