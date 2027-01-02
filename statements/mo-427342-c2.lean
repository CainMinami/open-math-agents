-- corrects: mo-427342
import Mathlib

/-!
Bernoulli numbers and the chromatic filtration on the stable homotopy groups of spheres,
https://mathoverflow.net/questions/427342
Credit: @pankajarm

Background result on the height-one input quoted in the question: for every `k ≥ 1`,
`ζ(1 - 2k) = -B_{2k}/(2k)` (so `B_{2k}/k = -2 ζ(1-2k)`), and `B_{2k}` is nonzero with sign
`(-1)^(k+1)`, so these zeta values never vanish. Not covered: anything about the chromatic
filtration or the higher layers, which is the question (Neil Strickland's comment explains why
Bernoulli numbers are not expected there).
-/

namespace OMA.S_mo_427342_c2

theorem main : ∀ k : ℕ, 1 ≤ k →
    riemannZeta (1 - 2 * k) = -((bernoulli (2 * k) : ℚ) : ℂ) / (2 * k) ∧
    0 < (-1 : ℝ) ^ (k + 1) * ((bernoulli (2 * k) : ℚ) : ℝ) := by
  sorry

end OMA.S_mo_427342_c2
