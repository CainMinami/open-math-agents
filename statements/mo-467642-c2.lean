-- corrects: mo-467642
import Mathlib

/-!
A puzzle with magic Egyptian tilings, https://mathoverflow.net/questions/467642
Credit: @pankajarm
Background result: for every n ≥ 9 there is a composite Egyptian unity sum set of size n (n distinct
integers, each > 1 and not prime, whose reciprocals sum to 1), so the denominator of r(n) is never zero and
r(n) is defined for all n ≥ 9, as the question asserts. Proof: the examples of sizes 9 and 10 from the
question, then replace the largest element m by 2m, 3m, 6m. The limit and growth of r(n), and the tilings
themselves, are not covered.
-/

namespace OMA.S_mo_467642_c2

/-- `S` is a composite Egyptian unity sum set of size `n`. -/
def IsCompositeEUSS (n : ℕ) (S : Finset ℕ) : Prop :=
  S.card = n ∧ (∀ c ∈ S, 1 < c ∧ ¬ c.Prime) ∧ (∑ c ∈ S, (1 : ℚ) / c) = 1

theorem main : ∀ n : ℕ, 9 ≤ n → ∃ S : Finset ℕ, IsCompositeEUSS n S := by sorry

end OMA.S_mo_467642_c2
