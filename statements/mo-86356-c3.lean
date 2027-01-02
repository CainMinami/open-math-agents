-- corrects: mo-86356-c2
import Mathlib

/-!
Expected operator norm of inverse Wishart matrix, https://mathoverflow.net/questions/86356

Let `X` be an `n × p` matrix with independent standard Gaussian entries, `1 ≤ p`, `p + 1 < n`,
and `W = Xᵀ X`, a white Wishart matrix `W_p(n, I)`.

The previous edition `mo-86356-c2` proved only almost-sure positive definiteness of `W` and the
lower bound `(1 / n : ENNReal) ≤ E ‖W⁻¹‖_op`, leaving open the upper bound `O(n⁻¹)` asked for in
the source question when `p / n → c < 1`.

This corrected edition retains the almost-sure positive definiteness and the `1 / n` lower bound
from `mo-86356-c2`, and adds the requested upper bound: for every `c < 1`, there exists a constant
`C > 0` depending only on `c` such that for all `1 ≤ p`, `p + 1 < n` with `p ≤ c * n`, the
expected Euclidean operator norm of `W⁻¹` satisfies `E ‖W⁻¹‖_op ≤ C / n`. In particular, whenever
`p / n → c < 1`, `E ‖W⁻¹‖_op = O(n⁻¹)` (and hence `o(n⁻¹/²)`), and the expectation is finite.
-/

namespace OMA.S_mo_86356_c3

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ c : ℝ, c < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (n p : ℕ), 1 ≤ p → p + 1 < n → (p : ℝ) ≤ c * (n : ℝ) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : Ω → Matrix (Fin n) (Fin p) ℝ),
          iIndepFun (fun (ij : Fin n × Fin p) ω => X ω ij.1 ij.2) P →
          (∀ i j, HasLaw (fun ω => X ω i j) (gaussianReal 0 1) P) →
          (∀ᵐ ω ∂P, ((X ω).transpose * X ω).PosDef) ∧
          (1 / n : ENNReal) ≤
            ∫⁻ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) ((X ω).transpose * X ω)⁻¹‖ₑ ∂P ∧
          ∫⁻ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) ((X ω).transpose * X ω)⁻¹‖ₑ ∂P ≤
            ENNReal.ofReal (C / (n : ℝ)) := by sorry

end OMA.S_mo_86356_c3
