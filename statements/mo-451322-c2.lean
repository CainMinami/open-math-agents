-- corrects: mo-451322
import Mathlib

/-!
Extensions of Euler–Maclaurin formula, https://mathoverflow.net/questions/451322
Credit: @pankajarm
Partial answer, at zeroth order of Euler–Maclaurin (sum ≈ integral). (1) For `h` antitone on `[x₀, x₀ + N]`,
`0 ≤ ∑_{i<N} h(x₀+i) - ∫_{x₀}^{x₀+N} h ≤ h x₀ - h (x₀+N)`. (2) A logarithmic singularity (as in `ln f` at a
simple zero of `f`, or `ln Γ` at a pole) is integrable, `∫₀¹ log = -1`, so the integral side stays finite while
the node value is undefined. (3) Pole singularities `1/x` (as in `Γ`) and `1/x²` (as in `1/f²`) are not
integrable on `[0, 1]`, so the integral side itself diverges. Higher Euler–Maclaurin corrections, the
Buchheit–Keßler and Waterman–Yos–Abodeely schemes, and the detection question are not covered.
-/

namespace OMA.S_mo_451322_c2

open Finset MeasureTheory

theorem main :
    (∀ (h : ℝ → ℝ) (x₀ : ℝ) (N : ℕ), AntitoneOn h (Set.Icc x₀ (x₀ + N)) →
      0 ≤ (∑ i ∈ range N, h (x₀ + i)) - ∫ x in x₀..x₀ + N, h x ∧
      (∑ i ∈ range N, h (x₀ + i)) - ∫ x in x₀..x₀ + N, h x ≤ h x₀ - h (x₀ + N)) ∧
    IntervalIntegrable Real.log volume 0 1 ∧ (∫ x in (0:ℝ)..1, Real.log x) = -1 ∧
    ¬ IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 ∧
    ¬ IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume 0 1 := by sorry

end OMA.S_mo_451322_c2
