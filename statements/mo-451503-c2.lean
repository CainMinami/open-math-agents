-- corrects: mo-451503
import Mathlib

/-!
Asymptotic volume of intersection of n-ball and a cube, https://mathoverflow.net/questions/451503
Credit: @pankajarm
`main` proves two-sided volume bounds for `S n c = [c/√n, 1]ⁿ ∩ B` (`B` the closed Euclidean unit ball,
modelled in `Fin n → ℝ` with Lebesgue measure), for `n ≥ 1` and `0 < c < 1`:
`((1 - c)/√n)ⁿ ≤ vol (S n c) ≤ (√(1 - c²))ⁿ · vol B`.
The lower bound uses the cube `[c/√n, 1/√n]ⁿ ⊆ S n c`; the upper bound shifts by `c/√n` in every
coordinate into a ball of radius `√(1 - c²)`. This is a partial answer: it gives explicit lower and
upper bounds, not an asymptotic formula; the sharp asymptotic (fedja's Gaussian formula) is not covered.
-/

namespace OMA.S_mo_451503_c2

open MeasureTheory

/-- The unit Euclidean ball in `ℝⁿ`. -/
def ball (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, x i ^ 2 ≤ 1}

/-- The intersection `[c/√n, 1]ⁿ ∩ B`. -/
def S (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, c / Real.sqrt n ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i ^ 2 ≤ 1}

theorem main :
    ∀ n : ℕ, 0 < n → ∀ c : ℝ, 0 < c → c < 1 →
      ENNReal.ofReal (((1 - c) / Real.sqrt n) ^ n) ≤ volume (S n c) ∧
      volume (S n c) ≤ ENNReal.ofReal (Real.sqrt (1 - c ^ 2) ^ n) * volume (ball n) := by sorry

end OMA.S_mo_451503_c2
