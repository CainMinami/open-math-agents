-- corrects: mo-266525
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# An accelerated evaluation of the fourth-power hydrogen series

Source: https://mathoverflow.net/questions/266525 (Zurab Silagadze, display (1))

Evaluate the actual fourth-power series, starting at 1. The first edition
concerns a square and a different weight from the previous question.

The explicit value below uses one standard regularized hypergeometric
function at 1, with parametric excess 5. Equivalently, in ordinary notation,

  10 - 84/π² - 4/(9π²) ₇F₆(1,1,1,1,1,1,16/7; 2,5/2,5/2,5/2,5/2,9/7; 1).

The finite approximation has an explicit one-sided error of order N⁻⁵.
This is a special-function evaluation. It does not assert a reduction
to elementary constants. For context, a comment by Carlo Beenakker
mentions direct hypergeometric representations for general powers:
https://mathoverflow.net/questions/266525#comment657775_266525
-/

namespace OMA.S_mo_266525_c2

noncomputable def fourth (x : ℝ) : ℝ :=
  (Real.Gamma x / Real.Gamma (x + 1 / 2)) ^ 4

noncomputable def correction (x : ℝ) : ℝ :=
  (7 * x + 2) * fourth x / (64 * x * (x + 1 / 2) ^ 4)

noncomputable def uppers : Multiset ℂ := {1, 1, 1, 1, 1, 1, 16 / 7}
noncomputable def lowers : Multiset ℂ := {2, 5 / 2, 5 / 2, 5 / 2, 5 / 2, 9 / 7}

noncomputable def value : ℝ :=
  10 - 84 / Real.pi ^ 2 -
    (9 / 64 * Complex.Gamma (9 / 7) * Complex.regularizedHGFun uppers lowers 1).re

noncomputable def approxSum (N : ℕ) : ℝ :=
  10 - 84 / Real.pi ^ 2 - ∑ k ∈ Finset.range N, correction (k + 1 : ℝ)

theorem main :
    HasSum (fun n : ℕ => (((n : ℝ) + 1 - 1 / 2) / (n + 1)) *
      (Real.Gamma (n + 1 : ℝ) / Real.Gamma ((n : ℝ) + 1 + 1 / 2)) ^ 4) value ∧
    ∀ N : ℕ, 1 ≤ N →
      value ≤ approxSum N ∧ approxSum N ≤ value + 9 / (320 * (N : ℝ) ^ 5) := by
  sorry

end OMA.S_mo_266525_c2
