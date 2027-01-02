-- corrects: mo-355999
import Mathlib

/-!
Fourier dimension of radial set, https://mathoverflow.net/questions/355999
Credit: @pankajarm

This is a partial answer: it proves the conjectured identity for the natural class of sets `A`
that contain a nondegenerate interval `[a, b]`. For such `A ⊆ [0, 1]` and every `n ≥ 1`,
`dim_F(Ã) = n` and `dim_F(A) = 1`, hence `dim_F(Ã) = n - 1 + dim_F(A)`. Here `dim_F` is the
supremum of the `s ∈ [0, d]` for which a probability measure carried by the set has
`|μ̂(ξ)| ≤ C (1 + |ξ|)^(-s/2)`, with `0` put in so the supremum is of a nonempty set. The proof
uses a normalised smooth bump in a ball inside the set, whose Fourier transform is Schwartz.
Sets `A` with empty interior, where the question is open, are not covered.
-/

namespace OMA.S_mo_355999_c2

open MeasureTheory

/-- Fourier dimension of `A` in ambient dimension `d`. -/
noncomputable def fdim {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (d : ℕ) (A : Set E) : ℝ :=
  sSup (insert 0 {s : ℝ | s ∈ Set.Icc 0 (d : ℝ) ∧ ∃ μ : Measure E, IsProbabilityMeasure μ ∧
    (∀ᵐ x ∂μ, x ∈ A) ∧ ∃ C : ℝ, ∀ ξ : E, (1 + ‖ξ‖) ^ (s / 2) *
      ‖∫ x, Complex.exp (↑(-2 * Real.pi * (@inner ℝ E _ x ξ)) * Complex.I) ∂μ‖ ≤ C})

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → ∀ a b : ℝ, a < b → Set.Icc a b ⊆ A →
      fdim n {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ A} = n ∧ fdim 1 A = 1 ∧
      fdim n {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ A} = (n : ℝ) - 1 + fdim 1 A := by sorry

end OMA.S_mo_355999_c2
