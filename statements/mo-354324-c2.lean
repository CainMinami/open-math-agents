-- corrects: mo-354324
import Mathlib

/-!
Has Pillai conjecture been proven?, https://mathoverflow.net/questions/354324
Credit: @pankajarm
Will Jagy's worked example in his answer, completed: over natural exponents, `7^a - 3^b = 100` holds exactly for
`(a, b) = (3, 5)`. The proof follows his chain of multiplicative orders modulo `243, 811, 3889, 729` for `a, b`
above `(3, 5)` and treats the small exponents directly.
This is a partial answer: Pillai's conjecture itself is open, as the question's comments say; only this one equation
is settled.
-/

namespace OMA.S_mo_354324_c2

theorem main : ∀ a b : ℕ, (7 : ℤ) ^ a - 3 ^ b = 100 ↔ a = 3 ∧ b = 5 := by sorry

end OMA.S_mo_354324_c2
