-- corrects: mo-366629
import Mathlib

namespace OMA.S_mo_366629_c2

noncomputable def iter (x : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => x
  | k + 1 => fun t => ∫ s in (0 : ℝ)..t, iter x k s

/-! MathOverflow 366629. We ask for a single sequence of coefficient functions
independent of the continuous input, with ordinary pointwise series convergence.
The term of index zero uses the input itself. -/
theorem main : ∃ f : ℕ → ℝ → ℝ → ℝ, ∀ α : ℝ, 0 < α → ∀ t : ℝ, 0 < t →
    ∀ x : ℝ → ℝ, Continuous x →
    Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, f k α t * iter x k t)
      Filter.atTop (nhds ((1 / Real.Gamma α) * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * x s)) := by
  sorry

end OMA.S_mo_366629_c2
