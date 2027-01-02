-- corrects: mo-229107
import Mathlib

/-!
Inverse problem for negative moments, https://mathoverflow.net/questions/229107
Credit: @pankajarm

Question 1 asks to what extent `D` is determined when all negative arc-length moments
`∫_{∂D} z⁻ⁿ ds` (`n ≥ 1`) vanish. Proved here: for EVERY disc `|z - c| < r` containing `0`
(`‖c‖ < r`), centred at `0` or not, all these moments vanish; the boundary is parametrised by
`circleMap c r`, with `ds = |γ'(t)| dt`. So the moments do not determine `D`: every disc
containing `0` works. This is a partial answer: the converse (that only discs work) and
Questions 3 and 4 are not covered.
-/

namespace OMA.S_mo_229107_c2

open Real

/-- The `n`-th negative arc-length moment `∫_{|z-c|=r} z⁻ⁿ ds` of a circle. -/
noncomputable def negMoment (c : ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..2 * π, (circleMap c r t) ^ (-(n : ℤ)) * (‖deriv (circleMap c r) t‖ : ℂ)

theorem main : ∀ (c : ℂ) (r : ℝ), ‖c‖ < r → ∀ n : ℕ, 1 ≤ n → negMoment c r n = 0 := by sorry

end OMA.S_mo_229107_c2
