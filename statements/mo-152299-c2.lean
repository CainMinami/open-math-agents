-- corrects: mo-152299
import Mathlib

/-!
MathOverflow 152299. For any rational step, the increment of the real
digamma function is a convergent series of reciprocal differences.
For positive integer steps this series telescopes to the usual finite sum.
-/
namespace OMA.S_mo_152299_c2

noncomputable def psi : ℝ → ℝ := deriv (Real.log ∘ Real.Gamma)

theorem main : ∀ (x : ℝ) (r : ℚ), (∀ k : ℕ, x ≠ - (k : ℝ)) →
    (∀ k : ℕ, x + (r : ℝ) ≠ - (k : ℝ)) →
    Filter.Tendsto (fun n : ℕ => psi x + ∑ k ∈ Finset.range n,
      ((x + k)⁻¹ - (x + (r : ℝ) + k)⁻¹))
      Filter.atTop (nhds (psi (x + (r : ℝ)))) := by sorry

end OMA.S_mo_152299_c2
