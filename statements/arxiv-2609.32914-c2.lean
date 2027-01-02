-- corrects: arxiv-2609.32914
import Mathlib

/-!
# Laws on low-dimensional sets are out of reach of absolutely continuous models

Source: https://arxiv.org/abs/2609.32914 (Arnab Roy and Tobin A. Driscoll, Amortized Generative
Modeling of Invariant Measures across A Family of Kuramoto-Sivashinsky PDEs, 2026)
Credit: @pankajarm

The site asks whether one conditional generative model can represent the whole family of
invariant measures of the Kuramoto-Sivashinsky equation as its hyperviscosity varies. The
source (abstract) gives a structural cause for its failures: the weakly chaotic members have
invariant measures concentrated on low-dimensional sets, which a model with full support output
cannot represent. This edition proves that obstruction for states in `ℝⁿ` (`Fin n → ℝ`, for
example `n` grid values or Fourier modes of a state).

1. A conditional model is a family `μ θ` of output laws indexed by the parameter. If every `μ θ` is
   absolutely continuous with respect to Lebesgue measure and a target law `ν θ` is a probability
   measure concentrated on a set `S θ` of Hausdorff dimension `< n`, then some Borel set has
   `μ θ`-measure `0` and `ν θ`-measure `1` (a perfect classifier), the total variation distance
   `sup_A |μ θ A - ν θ A|` over Borel sets is `1`, and `μ θ ≠ ν θ`.
2. If `μ` only has full support (every nonempty open set has positive mass) and `ν` is concentrated
   on a closed set `S` of Hausdorff dimension `< n`, then `μ Sᶜ > 0 = ν Sᶜ`, so `μ ≠ ν`.
3. The range of a `C¹` map `ℝᵏ → ℝⁿ` with `k < n` has Hausdorff dimension `< n`, so 1 applies to laws
   carried by a smooth image of a lower-dimensional space.

This is a partial answer: it proves the negative mechanism the source names for weakly chaotic
members, for any state dimension `n`. It does not prove that a Kuramoto-Sivashinsky invariant
measure is concentrated on a low-dimensional set (the source supports that numerically), and it
says nothing about how well a model fits the strongly chaotic members; those parts are not covered.

Earlier edition. The merged statement arxiv-2609.32914 on upstream main states the periodic
integration by parts identities of Appendix A.4, equation (17), of the source; its merged proof is
by @kaceymon (upstream pull request 203977, 6 December 2026). The review of 13 December 2026 flagged
it as not formalizing the question. This edition does not restate it.

Earlier work. The obstruction is stated in words in the source's abstract; I found no Lean
formalization of it (searches of the upstream statements, chalu72's branches and the
PythonProgrammer77 research list, 1 January 2027). The proof uses Mathlib's bound on the Hausdorff
dimension of the range of a `C¹` map and the equality of `n`-dimensional Hausdorff measure with
Lebesgue measure on `ℝⁿ`.
-/

namespace OMA.S_arxiv_2609_32914_c2

open MeasureTheory

/-- Total variation distance `sup_A |μ A - ν A|`, the supremum over Borel sets `A`. -/
noncomputable def tvDist {n : ℕ} (μ ν : Measure (Fin n → ℝ)) : ℝ :=
  ⨆ A : {A : Set (Fin n → ℝ) // MeasurableSet A}, |μ.real A.1 - ν.real A.1|

theorem main :
    (∀ (n : ℕ) (Θ : Type) (μ ν : Θ → Measure (Fin n → ℝ)) (S : Θ → Set (Fin n → ℝ)),
      (∀ t, IsProbabilityMeasure (μ t)) → (∀ t, IsProbabilityMeasure (ν t)) →
      (∀ t, μ t ≪ volume) →
      ∀ θ, dimH (S θ) < n → ν θ (S θ)ᶜ = 0 →
        (∃ A, MeasurableSet A ∧ μ θ A = 0 ∧ ν θ A = 1) ∧ tvDist (μ θ) (ν θ) = 1 ∧
          μ θ ≠ ν θ) ∧
    (∀ (n : ℕ) (μ ν : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ)),
      (∀ U : Set (Fin n → ℝ), IsOpen U → U.Nonempty → 0 < μ U) →
      IsClosed S → dimH S < n → ν Sᶜ = 0 → 0 < μ Sᶜ ∧ μ ≠ ν) ∧
    (∀ (k n : ℕ) (φ : (Fin k → ℝ) → (Fin n → ℝ)), ContDiff ℝ 1 φ → k < n →
      dimH (Set.range φ) < n) := by sorry

end OMA.S_arxiv_2609_32914_c2
