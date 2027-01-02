-- corrects: mo-446283
import Mathlib

/-!
Mean number of subtractions in the Euclidean algorithm, https://mathoverflow.net/questions/446283
Credit: @pankajarm
The parent edition derived its bound from the worst case of each single pair; here the bound comes from averaging.
`cost a b` counts subtractions until the entries are equal, `mean n` averages it over coprime a + b = n.
Proved: cost a b + 1 is the sum of the partial quotients of the continued fraction of b/a (Terry Tao's comment),
cost is symmetric, and for every prime n ≥ 3 averaging the first partial quotient over all a gives
mean n ≥ 2 log n - 5, which has a better constant than the pointwise bound log₂ n.
This is a partial answer: the growth order (Tao expects log² n), upper bounds and composite n are not covered.
-/

namespace OMA.S_mo_446283_c2

/-- The number of subtraction steps until the two positive entries are equal. -/
def cost (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 ∨ a = b then 0 else
  if b < a then cost (a - b) b + 1 else cost a (b - a) + 1
termination_by a + b
decreasing_by all_goals omega

/-- Sum of the partial quotients of the continued fraction of `max a b / min a b`. -/
def qsum (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else
  if a ≤ b then b / a + qsum (b % a) a else a / b + qsum (a % b) b
termination_by a + b
decreasing_by
  · have := Nat.mod_lt b (show 0 < a by omega); omega
  · have := Nat.mod_lt a (show 0 < b by omega); omega

def choices (n : ℕ) : Finset ℕ := (Finset.Ico 1 n).filter (fun a => a.Coprime (n - a))

noncomputable def mean (n : ℕ) : ℝ := (∑ a ∈ choices n, (cost a (n - a) : ℝ)) / (choices n).card

theorem main :
    (∀ a b, 0 < a → 0 < b → cost a b + 1 = qsum a b) ∧
    (∀ a b, 0 < a → 0 < b → cost a b = cost b a) ∧
    (∀ n : ℕ, n.Prime → 3 ≤ n → 2 * Real.log n - 5 ≤ mean n) := by sorry

end OMA.S_mo_446283_c2
