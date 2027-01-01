-- corrects: mo-202502
import Mathlib

/-!
MathOverflow 202502. We work with the laws of real random variables.
A geometric upper envelope on the survival function transfers to an explicit
bound at every threshold. Such an envelope exists for every grid origin and positive mesh.
Conversely even an arbitrarily small positive tail probability at any one
specified threshold gives no upper bound below one at any specified threshold.
-/
open MeasureTheory ProbabilityTheory Set
namespace OMA.S_mo_202502_c2

def MGFOrder (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
  ∀ t : ℝ, 0 < t →
    Integrable (fun x : ℝ => Real.exp (t * x)) μ ∧
    Integrable (fun x : ℝ => Real.exp (t * x)) ν ∧
    mgf id μ t ≤ mgf id ν t

theorem main :
    (∀ (μ ν : Measure ℝ), MGFOrder μ ν →
      ∀ (b d : ℝ), 0 < d →
      (∃ p : ℝ, 0 ≤ p ∧ ∀ n : ℕ, ν.real (Ioi (b + n * d)) ≤ p / 4 ^ n) ∧
      ∀ p : ℝ, 0 ≤ p →
      (∀ n : ℕ, ν.real (Ioi (b + n * d)) ≤ p / 4 ^ n) →
      ∀ x : ℝ, μ.real (Ioi x) ≤ (1 + 2 * p) * Real.exp ((Real.log 2 / d) * (b - x))) ∧
    (∀ x y p : ℝ, 0 < p → p ≤ 1 →
      ∃ μ ν : Measure ℝ, MGFOrder μ ν ∧ μ.real (Ioi x) = 1 ∧ ν.real (Ioi y) = p) := by
  sorry

end OMA.S_mo_202502_c2
