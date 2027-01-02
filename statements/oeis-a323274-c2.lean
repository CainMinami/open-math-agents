-- corrects: oeis-a323274
import Mathlib

/-!
https://oeis.org/A323274 (offset zero). We use the title and table for a.
Kimberling's printed b is positive and strictly decreasing in the proposed
range. We also resolve the increasing-ratio interpretation r, indexing
each quotient by its numerator to match the proposed bounds. The upper
bound on the increment has exactly one exception in the proposed range.
-/
namespace OMA.S_oeis_a323274_c2

noncomputable def a (n : ℕ) : ℤ :=
  ⌈1 / (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ))⌉

noncomputable def b (n : ℕ) : ℝ := (a n : ℝ) / (a (n + 1) : ℝ)

noncomputable def r (n : ℕ) : ℝ := (a n : ℝ) / (a (n - 1) : ℝ)

theorem main : ∀ n : ℕ, 3 < n →
    (0 < b n ∧ b n < 1 ∧ b (n + 1) - b n < 0) ∧
    ((n : ℝ) + 1 < r n ∧ r n < (n : ℝ) + 2) ∧
    0 < r (n + 1) - r n ∧ (r (n + 1) - r n < 1 ↔ 4 < n) := by sorry

end OMA.S_oeis_a323274_c2
