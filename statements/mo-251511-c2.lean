-- corrects: mo-251511
import Mathlib

/-!
# Exact finite-sample distribution of the top log-chi-square spacing

Source https://mathoverflow.net/questions/251511

Write the sample size as n + 2 to include every size at least two.
Under the product of standard Gaussian laws the transformed coordinates
are independent log-chi-square variables. Lean's value at zero is immaterial
since a Gaussian coordinate equals zero with probability zero.
Removing just one maximizing index counts ties with multiplicity.
The right side uses only a one-dimensional Gaussian integral and the
strict distribution function of a single transformed coordinate.
-/

namespace OMA.S_mo_251511_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def logSq (z : ℝ) : ℝ := Real.log (z ^ 2)

noncomputable def topIndex {m : ℕ} (x : Fin (m + 1) → ℝ) : Fin (m + 1) :=
  (Finset.exists_max_image Finset.univ x Finset.univ_nonempty).choose

noncomputable def largest {m : ℕ} (x : Fin (m + 1) → ℝ) : ℝ :=
  x (topIndex x)

noncomputable def secondLargest {n : ℕ} (x : Fin (n + 2) → ℝ) : ℝ :=
  largest (fun j : Fin (n + 1) => x ((topIndex x).succAbove j))

theorem main : ∀ (n : ℕ) (t : ℝ),
    let γ := gaussianReal 0 1
    let d := t / (↑(n + 2 : ℕ) : ℝ)
    (Measure.pi (fun _ : Fin (n + 2) => γ))
      {z | largest (logSq ∘ z) - secondLargest (logSq ∘ z) ≤ d} =
    if t < 0 then 0 else
      1 - (↑(n + 2 : ℕ) : ℝ≥0∞) *
        ∫⁻ u, (γ {v | logSq v < logSq u - d}) ^ (n + 1) ∂γ := by
  sorry

end OMA.S_mo_251511_c2
