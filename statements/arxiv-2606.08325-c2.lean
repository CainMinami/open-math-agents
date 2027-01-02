-- corrects: arxiv-2606.08325
import Mathlib

/-!
# A summability criterion for the normality of polynomial values of random binary numbers

Source: https://arxiv.org/abs/2606.08325 (version 1), Section 1.1, Conjecture 1.5: "Let P ∈ ℝ[x]
have degree d ≥ 2. There is an absolute constant c_d > 0, depending only on the degree d, with the
following property. If ∑_(s ≥ 1) s exp(-c_d R_d(s)) < ∞, then P(X) is almost surely absolutely
normal."

**What was wrong.** The statement was Theorem 1.1 of the source, a sufficient condition with a power
of a logarithm, which is proved there.

**What changed.** Conjecture 1.5 is stated. The source says "We are unfortunately not able to prove
this". It proves the case P = x² (Theorem 1.3). The other question of the source, to understand the
critical window, asks for a description and has no exact form.

Notes.
* X = ∑_(n ≥ 1) ξ_n 2^(-n), where the ξ_n are independent, ξ_n is 0 or 1, p_n = ℙ(ξ_n = 1) and
  v_n = p_n (1 - p_n). In the code ξ also has a value at the index 0, which is not used.
* R_d(s) is the sum of v_(i_1) ⋯ v_(i_d) over 1 ≤ i_1 < ⋯ < i_d with i_1 + ⋯ + i_d = s. So it is
  a sum over the sets of d elements of {1, ..., s} with the sum s. The empty sum is 0.
* The constant depends only on d: it is chosen before the polynomial and the probabilities.
* A real number is absolutely normal if in every integer base b ≥ 2 every block of k digits occurs
  with the frequency b^(-k). The k digits after the position n of x are given by
  ⌊b^(n+k) x⌋ mod b^k. For a negative x these are the digits of the fractional part, which does not
  change the notion.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_arxiv_2606_08325_c2

/-- Every block of k ≥ 1 digits in base b ≥ 2 has the asymptotic frequency b^(-k). The block is
given by the integer w with these digits. -/
def AbsolutelyNormal (x : ℝ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ k : ℕ, 1 ≤ k → ∀ w : ℤ, 0 ≤ w → w < (b : ℤ) ^ k →
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
      ⌊(b : ℝ) ^ (n + k) * x⌋ % (b : ℤ) ^ k = w).card : ℝ) / N) atTop (𝓝 (1 / (b : ℝ) ^ k))

/-- The interaction function R_d(s). -/
noncomputable def interaction (v : ℕ → ℝ) (d s : ℕ) : ℝ :=
  ∑ I ∈ ((Finset.Icc 1 s).powersetCard d).filter (fun I => ∑ i ∈ I, i = s), ∏ i ∈ I, v i

/-- The number with the binary digits ξ_1, ξ_2, ... -/
noncomputable def binaryValue (ξ : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if ξ (n + 1) = true then (1 / 2 : ℝ) ^ (n + 1) else 0

/-- The summability criterion for all polynomials of degree d ≥ 2. -/
theorem main : ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ P : Polynomial ℝ, P.natDegree = d →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ξ : ℕ → Ω → Bool) (v : ℕ → ℝ),
        (∀ n, Measurable (ξ n)) → iIndepFun ξ μ →
        (∀ n, v n = (μ {ω | ξ n ω = true}).toReal * (1 - (μ {ω | ξ n ω = true}).toReal)) →
        Summable (fun s : ℕ => (s : ℝ) * Real.exp (-c * interaction v d s)) →
          ∀ᵐ ω ∂μ, AbsolutelyNormal (P.eval (binaryValue fun n => ξ n ω)) := by
  sorry

end OMA.S_arxiv_2606_08325_c2
