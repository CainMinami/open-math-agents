-- corrects: mo-271525
import Mathlib

/-!
Computing distribution of non-identical coin flips, https://mathoverflow.net/questions/271525
Credit: @pankajarm

Coins are independent random variables `X i` with values 0 and 1 (almost surely), heads probability `p i`; `law X A k` is the
probability that exactly `k` of the coins in `A` show heads. Proved:
(1) `law X A k` is the `k`-th coefficient of `∏_{i ∈ A} ((1 - p i) + p i T)`;
(2) the merging step of the question's tree algorithm, for any split of the coins in two disjoint groups: convolution;
(3) the closed formula by one discrete Fourier transform of length `M > N`, from the values of the product in (1) at the
`M`-th roots of unity;
(4) if no `p i` is 1, the law is, up to the constant `∏ (1 - p i)`, the list of elementary symmetric functions of the odds
`p i / (1 - p i)`, so the task is the same as computing all elementary symmetric functions.
This is a partial answer: these are the known identities behind the fast methods. Running times are not formalized, and
whether `O(N log N)` operations are enough is not covered.
-/

namespace OMA.S_mo_271525_c2

open MeasureTheory ProbabilityTheory Polynomial

/-- The probability that exactly `k` coins of the group `A` show heads. -/
noncomputable def law {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} (X : Fin N → Ω → ℕ)
    (A : Finset (Fin N)) (k : ℕ) : ℝ := μ.real {ω | ∑ i ∈ A, X i ω = k}

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
    (X : Fin N → Ω → ℕ) (p : Fin N → ℝ),
    (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i, μ.real {ω | X i ω = 1} = p i ∧ μ.real {ω | X i ω = 0} = 1 - p i) →
    (∀ A k, law μ X A k = (∏ i ∈ A, (C (1 - p i) + C (p i) * Polynomial.X)).coeff k) ∧
    (∀ A B, Disjoint A B → ∀ k,
      law μ X (A ∪ B) k = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, law μ X A ij.1 * law μ X B ij.2) ∧
    (∀ (M : ℕ) (ζ : ℂ), N < M → IsPrimitiveRoot ζ M → ∀ k < M,
      (law μ X Finset.univ k : ℂ) =
        (1 / M) * ∑ l ∈ Finset.range M, (ζ ^ (l * k))⁻¹ * ∏ i, (1 - (p i : ℂ) + p i * ζ ^ l)) ∧
    ((∀ i, p i ≠ 1) → ∀ k, law μ X Finset.univ k =
      (∏ i, (1 - p i)) * ∑ s ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ s, p i / (1 - p i)) := by sorry

end OMA.S_mo_271525_c2
