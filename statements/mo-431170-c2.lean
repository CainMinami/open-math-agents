-- corrects: mo-431170
import Mathlib

/-!
Questions in number theory related to NC and P-completeness, https://mathoverflow.net/questions/431170
Credit: @pankajarm
Construction for the two problems the question poses ("the Euclidean algorithm solves both"): an
explicit extended Euclidean recursion `xgcd` returns Bézout coefficients, a x + b y = gcd(a, b), and
`solve a b c` returns a solution of a x + b y = c whenever one exists and `none` exactly when none
exists (iff gcd(a, b) ∤ c). So problem 2 reduces to computing gcd with coefficients. This is a
partial answer: the complexity questions (NC, P-completeness) are not covered.
-/

namespace OMA.S_mo_431170_c2

/-- Extended Euclidean algorithm: `xgcd a b = (x, y)` with `a x + b y = gcd a b`. -/
def xgcd (a b : ℕ) : ℤ × ℤ :=
  if h : a = 0 then (0, 1) else
    have : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero h)
    let p := xgcd (b % a) a
    (p.2 - ((b / a : ℕ) : ℤ) * p.1, p.1)
termination_by a

/-- A solver for `a x + b y = c`, built from `xgcd`. -/
def solve (a b c : ℕ) : Option (ℤ × ℤ) :=
  if Nat.gcd a b ∣ c then
    some ((xgcd a b).1 * ((c / Nat.gcd a b : ℕ) : ℤ), (xgcd a b).2 * ((c / Nat.gcd a b : ℕ) : ℤ))
  else none

theorem main :
    (∀ a b : ℕ, (a : ℤ) * (xgcd a b).1 + (b : ℤ) * (xgcd a b).2 = (Nat.gcd a b : ℤ)) ∧
    (∀ a b c : ℕ, ∀ p : ℤ × ℤ, solve a b c = some p → (a : ℤ) * p.1 + (b : ℤ) * p.2 = c) ∧
    (∀ a b c : ℕ, solve a b c = none ↔ ¬ ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = c) := by
  sorry

end OMA.S_mo_431170_c2
