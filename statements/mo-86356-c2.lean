-- corrects: mo-86356
import Mathlib

/-!
Expected operator norm of inverse Wishart matrix, https://mathoverflow.net/questions/86356
Credit: @pankajarm

Let `X` be an `n × p` matrix with independent standard Gaussian entries, `1 ≤ p ≤ n`, and `W = Xᵀ X`, a white
Wishart matrix `W_p(n, I)`. Then `W` is almost surely positive definite (so invertible), and
`E ‖W⁻¹‖_op ≥ 1/n`. So the order `1/n` asked about in the question cannot be improved, for any growth of `p`.
The expectation is a Lebesgue integral with values in `[0, ∞]`, so no integrability is assumed.
The lower bound was suggested by cardinal in a comment. The parent statement had no random matrix and no expectation.
This is a partial answer: it settles the lower bound only; the upper bound `O(1/n)` for `p/n → c < 1` is not proved.
-/

namespace OMA.S_mo_86356_c2

open MeasureTheory ProbabilityTheory

theorem main : ∀ (n p : ℕ), 1 ≤ p → p ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Matrix (Fin n) (Fin p) ℝ),
      iIndepFun (fun (ij : Fin n × Fin p) ω => X ω ij.1 ij.2) P →
      (∀ i j, HasLaw (fun ω => X ω i j) (gaussianReal 0 1) P) →
      (∀ᵐ ω ∂P, ((X ω).transpose * X ω).PosDef) ∧
      (1 / n : ENNReal) ≤
        ∫⁻ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) ((X ω).transpose * X ω)⁻¹‖ₑ ∂P := by sorry

end OMA.S_mo_86356_c2
