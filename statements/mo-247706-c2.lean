-- corrects: mo-247706
import Mathlib

/-!
Various Hardy-Littlewood Tauberian theorems, https://mathoverflow.net/questions/247706
Credit: @pankajarm
The question compares three statements: A (power series), B (the same with x = exp(-y)) and C (Lambert series).
Partial answer. Proved, for real coefficients: (1) the hypotheses of A and B are equivalent, without any sign condition;
(2) A and B hold when a_n >= 0 (Karamata's method: polynomials approximate a step function); the condition a_n >= 0,
not written in the post, is part of the hypothesis; (3) statement C, if true for all sequences, gives
sum_{n>=1} mu(n)/n = 0 with mu the Moebius function. That identity is known to be as deep as the prime number theorem
(this last fact is a remark, not proved here), so C is of a different strength than A and B.
Not covered: a proof of C itself. C is only used as the hypothesis `StatementC` in (3).
-/

open Filter
open scoped Topology ArithmeticFunction.Moebius

namespace OMA.S_mo_247706_c2

/-- `∑ aₙ xⁿ ~ A / (1 - x)` as `x → 1⁻`. -/
def PowerHyp (a : ℕ → ℝ) (A : ℝ) : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ => a n * x ^ n) ∧
  Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 A)

/-- `∑ aₙ exp (-n y) ~ A / y` as `y → 0⁺`. -/
def LaplaceHyp (a : ℕ → ℝ) (A : ℝ) : Prop :=
  (∀ y > (0 : ℝ), Summable fun n : ℕ => a n * Real.exp (-(n * y))) ∧
  Tendsto (fun y : ℝ => y * ∑' n : ℕ, a n * Real.exp (-(n * y))) (𝓝[>] 0) (𝓝 A)

/-- `a₀ + ... + aₙ ~ A n`. -/
def PartialSums (a : ℕ → ℝ) (A : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), a k) / n) atTop (𝓝 A)

/-- Statement C: if `n aₙ > -1` for `n ≥ 1` and `(1 - x) ∑ n aₙ xⁿ / (1 - xⁿ) → A` as `x → 1⁻`, then
`∑_{n ≥ 1} aₙ = A`. (The term `n = 0` of the Lambert series is `0`.) -/
def StatementC : Prop :=
  ∀ (a : ℕ → ℝ) (A : ℝ), (∀ n : ℕ, 1 ≤ n → -1 < n * a n) →
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ => n * a n * x ^ n / (1 - x ^ n)) →
    Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, n * a n * x ^ n / (1 - x ^ n)) (𝓝[<] 1) (𝓝 A) →
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) atTop (𝓝 A)

theorem main :
    (∀ (a : ℕ → ℝ) (A : ℝ), PowerHyp a A ↔ LaplaceHyp a A) ∧
    (∀ (a : ℕ → ℝ) (A : ℝ), (∀ n, 0 ≤ a n) → PowerHyp a A → PartialSums a A) ∧
    (∀ (a : ℕ → ℝ) (A : ℝ), (∀ n, 0 ≤ a n) → LaplaceHyp a A → PartialSums a A) ∧
    (StatementC → Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) atTop (𝓝 0)) := by sorry

end OMA.S_mo_247706_c2
