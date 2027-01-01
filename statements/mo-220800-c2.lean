-- corrects: mo-220800
import Mathlib

/-!
gappy3000, https://mathoverflow.net/questions/220800 (CC BY-SA 3.0).
Following the sign correction suggested in the comments, bound the probability
that adding Y decreases the maximum absolute value by at least ε.
The constant may depend on both laws. The two product measures model independent
i.i.d. samples of size n + 1, with the sup norm on each sample.
-/
namespace OMA.S_mo_220800_c2
open MeasureTheory
abbrev Arr (n : ℕ) := Fin (n+1) → ℝ
def standard (μ : Measure ℝ) : Prop := IsProbabilityMeasure μ ∧ Integrable id μ ∧
  Integrable (fun x : ℝ => x^2) μ ∧ (∫ x, x ∂μ)=0 ∧ (∫ x, x^2 ∂μ)=1
noncomputable def sample (n : ℕ) (μ : Measure ℝ) : Measure (Arr n) :=
  Measure.pi (fun _ => μ)
noncomputable def dropProb (μ ν : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((sample n μ).prod (sample n ν)).real {v | ‖v.1+v.2‖+t ≤ ‖v.1‖}

theorem main :
    ∀ μ ν : Measure ℝ, standard μ → standard ν →
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (ε : ℝ), 0 < ε →
        dropProb μ ν n ε < Real.exp (-c * ε^2) := by sorry

end OMA.S_mo_220800_c2
