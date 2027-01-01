-- corrects: mo-235223
import Mathlib

/-!
Precise estimate for probability an n-point set has diameter smaller than 1, https://mathoverflow.net/questions/235223
Credit: @pankajarm
This is a partial answer: exact formulas for the question's ratio f(n) in dimension one and for a cube in place of the ball.
With f(n) = |{(x₁,…,xₙ) : |xᵢ| < 1, |xᵢ - xⱼ| < 1}| / |{x : |x| < 1/2}|ⁿ (radius 1/2 in the denominator as corrected in the
comments), `main` proves for every n ≥ 1: (1) in the Euclidean line, d = 1, f(n) = n + 1 exactly; (2) in ℝ^d with the
maximum norm, so that balls are cubes, f(n) = (n + 1)^d exactly, for every d. In both cases the order is n^d, that of the
lower bound mentioned in the question. The Euclidean ball in dimension d ≥ 2 is not covered.
-/

namespace OMA.S_mo_235223_c2
open MeasureTheory

/-- Configurations of `n` points in the open unit ball of `E` with all pairwise distances less than 1. -/
def config (E : Type) [NormedAddCommGroup E] (n : ℕ) : Set (Fin n → E) :=
  {x | (∀ i, ‖x i‖ < 1) ∧ ∀ i j, ‖x i - x j‖ < 1}

/-- The ratio `f(n)` of the question, for the normed space `E` with its volume. -/
noncomputable def f (E : Type) [NormedAddCommGroup E] [MeasureSpace E] (n : ℕ) : ENNReal :=
  volume (config E n) / volume (Metric.ball (0 : E) (1 / 2)) ^ n

/-- `Fin d → ℝ` carries the maximum norm in Mathlib, and `EuclideanSpace ℝ (Fin 1)` the Euclidean norm. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      f (EuclideanSpace ℝ (Fin 1)) n = n + 1 ∧
      ∀ d : ℕ, f (Fin d → ℝ) n = (n + 1) ^ d := by sorry

end OMA.S_mo_235223_c2
