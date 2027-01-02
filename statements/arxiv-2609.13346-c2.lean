-- corrects: arxiv-2609.13346
import Mathlib

/-!
# The linearised measurement coefficient closes on traceless Hermitian fluctuations

Source: https://arxiv.org/abs/2609.13346 (Sangsidhya Kar, *A Dynamic Central Limit Theorem for
Mean-Field Quantum Filtering*), Open Problem 3 of Kolokoltsov's survey; what the source leaves
open is the one-sided conditional estimate above the leading order.

Credit: @pankajarm

The first edition of this problem stated Lemma 4.6, equation (21): the trace duality between
the linearised measurement coefficient and its observable-side adjoint. That identity is proved
there by expanding traces, and it says nothing about the fluctuation equation. This edition
states instead the structural facts that make the fluctuation equation of the source closed on
the space where the fluctuation lives, in the same modelling as the first edition: states and
observables are complex `d` by `d` matrices, `measurementDerivative` is the linearised
measurement coefficient at a state and `measurementAdjoint` its observable-side adjoint.

What is proved, for a state `γ` (positive semidefinite, of trace one) on `ℂ ^ d` with `d ≥ 2`.
* The trace law: the trace of `measurementDerivative L γ ξ` equals minus the innovation
  coefficient `((L + Lᴴ) * γ).trace` times the trace of `ξ`, for every matrix `ξ`.
* Closure: if `ξ` is Hermitian and traceless, which is where the fluctuation
  `√N (Γ⁽¹⁾ - γ)` of two states lies, then `measurementDerivative L γ ξ` is Hermitian and
  traceless again, so the linearised filter maps that space into itself.
* The dual statement: the adjoint sends the identity observable to the scalar matrix
  `-((L + Lᴴ) * γ).trace`, which is the trace law read on observables.
* The coefficient is additive and complex homogeneous in `ξ`, so it is the linear map the
  source's linearised filter asks for.

Scope: this settles the trace law, the closure of the linearised measurement coefficient on
traceless Hermitian matrices and its linearity; it is a background result about the equation
in which the source's open estimate is posed. The open problem itself, the one-sided
conditional estimate above the leading order, is not covered, and neither is any other clause
of the dynamic central limit theorem.
-/

namespace OMA.S_arxiv_2609_13346_c2

open scoped ComplexOrder Matrix

/-- The linearised measurement coefficient at a state, as in the source's filter equation. -/
def measurementDerivative {d : ℕ} (L γ ξ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  L * ξ + ξ * Lᴴ - ((L + Lᴴ) * ξ).trace • γ - ((L + Lᴴ) * γ).trace • ξ

/-- Its observable-side adjoint, as in Lemma 4.6. -/
def measurementAdjoint {d : ℕ} (L A γ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  A * L + Lᴴ * A - ((L + Lᴴ) * γ).trace • A - (A * γ).trace • (L + Lᴴ)

theorem main : ∀ (d : ℕ) (_hd : 2 ≤ d) (L γ : Matrix (Fin d) (Fin d) ℂ),
    γ.PosSemidef → γ.trace = 1 →
    (∀ ξ : Matrix (Fin d) (Fin d) ℂ,
        (measurementDerivative L γ ξ).trace = -((L + Lᴴ) * γ).trace * ξ.trace) ∧
    (∀ ξ : Matrix (Fin d) (Fin d) ℂ, ξ.IsHermitian → ξ.trace = 0 →
        (measurementDerivative L γ ξ).IsHermitian ∧ (measurementDerivative L γ ξ).trace = 0) ∧
    measurementAdjoint L 1 γ = (-((L + Lᴴ) * γ).trace) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
    (∀ ξ η : Matrix (Fin d) (Fin d) ℂ,
        measurementDerivative L γ (ξ + η)
          = measurementDerivative L γ ξ + measurementDerivative L γ η) ∧
    (∀ (c : ℂ) (ξ : Matrix (Fin d) (Fin d) ℂ),
        measurementDerivative L γ (c • ξ) = c • measurementDerivative L γ ξ) := by sorry

end OMA.S_arxiv_2609_13346_c2
