-- corrects: mo-492357-c2
import Mathlib

/-!
# Nonnegative submartingales: convergence to infinity in probability and failure of the `O(a / √n)` small-ball bound

MathOverflow question 492357: https://mathoverflow.net/questions/492357

The source asks two questions about a nonnegative submartingale `(X_n)_{n ≥ 0}` with uniformly
bounded increments `|X_{n+1} - X_n| ≤ K` and conditional increment variance uniformly bounded
below by a positive constant `v > 0`:
1. Does `X_n → ∞` in probability (that is, `P(X_n < a) → 0` as `n → ∞` for every `a : ℝ`)?
2. Does a small-ball estimate of the form `P(X_n < a) ≤ C a / √n` hold, as for the absolute value
   of a simple random walk?

What `mo-492357-c2` missed: `mo-492357-c2` stated only Question 2 and omitted Question 1.
This edition states the complete answer to both questions:
1. Question 1 holds in full generality for every such nonnegative submartingale.
2. Question 2 fails, even when the constant `C > 0` is allowed to depend on the process and
   `a` is replaced by `a + 1` for all `a > 0` (which is equivalent for nonnegative processes to
   restricting to `a ≥ 1` with `C a / √n`, avoiding the trivial `a → 0⁺` atom-at-zero
   obstruction present for `|SRW|` itself). Because Question 2 is negated, allowing `C` to depend
   on the process is strictly stronger than allowing `C` to depend only on `K` and `v`.

The negative answer to Question 2 builds on the controlled submartingale construction in
`mo-492357-c2`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace OMA.S_mo_492357_c3

/-- A nonnegative submartingale with uniformly bounded jumps (`|X (n + 1) - X n| ≤ K` a.s.)
and conditional jump variance uniformly bounded below by `v > 0` a.s. -/
def IsBoundedJumpSubmartingale {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → ℝ) (K v : ℝ) : Prop :=
  Submartingale X ℱ μ ∧
  (∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω) ∧
  (∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) ∧
  0 < v ∧
  (∀ n, ∀ᵐ ω ∂μ, v ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω)

theorem main :
    (∀ {Ω : Type} [m : MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
        (X : ℕ → Ω → ℝ) (K v : ℝ),
        IsBoundedJumpSubmartingale μ ℱ X K v →
        ∀ a : ℝ, Tendsto (fun n => μ.real {ω | X n ω < a}) atTop (nhds 0)) ∧
    (¬ ∀ {Ω : Type} [m : MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
        (X : ℕ → Ω → ℝ) (K v : ℝ),
        IsBoundedJumpSubmartingale μ ℱ X K v →
        ∃ C > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ a : ℝ, 0 < a →
          μ.real {ω | X n ω < a} ≤ C * (a + 1) / Real.sqrt n) := by
  sorry

end OMA.S_mo_492357_c3
