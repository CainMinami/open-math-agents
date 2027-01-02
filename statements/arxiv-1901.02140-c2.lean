-- corrects: arxiv-1901.02140
import Mathlib

/-!
Rationality of Seshadri constants on general blow ups of ℙ², https://arxiv.org/abs/1901.02140
Credit: @pankajarm
Partial answer: the numerical part of Theorem 4.1 of Ł. Farnik, K. Hanumanthu, J. Huizenga, D. Schmitz and T. Szemberg, proved for
every r ≥ 10. With μ₀ the number of that theorem, and √r < μ < √(r + 1), a test pair (dH - ∑ mᵢEᵢ, t) with the inequalities (∗) and (∗∗)
exists if and only if μ₀ ≤ μ. The direction "no test pair for μ < μ₀" is Proposition 4.3 of the paper, in which a computer
search is used for 10 ≤ r ≤ 19; the other direction uses the classes in the proof of Theorem 2.5.
Not covered: Conjecture 3.6, which the paper assumes in order to pass from submaximal curves to test pairs, and the existence of the
singular curves of Theorem 2.5. So the submaximality threshold itself is not determined here.
-/

namespace OMA.S_arxiv_1901_02140_c2

/-- The number `μ₀` of Theorem 4.1. -/
noncomputable def mu0 (r : ℕ) : ℝ :=
  if r = 10 then 77 / 24 else if r = 11 then 4 - √3 / 3 else if r = 13 then (26 - √13) / 6 else √(r + 1)

/-- Definition 4.2: the class `d H - ∑ mᵢ Eᵢ` and the integer `t` form a test pair. -/
def IsTestPair (d t : ℕ) : Prop := 2 ≤ d ∧ 1 ≤ t ∧ t < d

/-- The inequality (∗): `L(μ) · C / t ≤ √(L(μ)²)`, where `L(μ) = μ H - ∑ Eᵢ`. -/
def IneqSesh {r : ℕ} (μ : ℝ) (d t : ℕ) (m : Fin r → ℕ) : Prop :=
  (μ * d - ∑ i, (m i : ℝ)) / t ≤ √(μ ^ 2 - r)

/-- The inequality (∗∗): `C(d+2, 2) - ∑ C(mᵢ+1, 2) > max (C(t+1, 2) - 2) 0`. -/
def IneqDim {r : ℕ} (d t : ℕ) (m : Fin r → ℕ) : Prop :=
  max (((t + 1).choose 2 : ℤ) - 2) 0 < ((d + 2).choose 2 : ℤ) - ∑ i, ((m i + 1).choose 2 : ℤ)

theorem main : ∀ (r : ℕ) (μ : ℝ), 10 ≤ r → √r < μ → μ < √(r + 1) →
    ((∃ (d t : ℕ) (m : Fin r → ℕ), IsTestPair d t ∧ IneqSesh μ d t m ∧ IneqDim d t m) ↔ mu0 r ≤ μ) := by sorry

end OMA.S_arxiv_1901_02140_c2
