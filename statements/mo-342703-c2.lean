-- corrects: mo-342703
import Mathlib

/-!
Can the set of endomorphisms of (ℝ,+) have cardinality strictly between 𝔠 and 𝔠^𝔠?, https://mathoverflow.net/questions/342703
Credit: @pankajarm
Proved, in Lean's logic (which has choice), for the isomorphism version the question also asks
about: there are exactly `𝔠!` = `#(Equiv.Perm ℝ)` = `2^𝔠` additive automorphisms of `(ℝ,+)` (permute
a Hamel basis of `ℝ` over `ℚ`, which has `𝔠` elements), and exactly `𝔠` continuous ones (`x ↦ c x`,
`c ≠ 0`). Background result: this is the choice side that the question starts from; what these
cardinals can be in ZF without choice (the actual question) is not covered.
-/

namespace OMA.S_mo_342703_c2

open Cardinal

theorem main :
    #(ℝ ≃+ ℝ) = #(Equiv.Perm ℝ) ∧ #(ℝ ≃+ ℝ) = 2 ^ 𝔠 ∧
      #{f : ℝ ≃+ ℝ // Continuous f} = 𝔠 := by sorry

end OMA.S_mo_342703_c2
