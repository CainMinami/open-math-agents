-- corrects: mo-481819
import Mathlib

/-!
Modularity from cubic reciprocity: does it generalize?, https://mathoverflow.net/questions/481819
Credit: @pankajarm
Partial answer: the elementary counts behind the question, for a prime `p` not dividing `a`. (1) For every `n ≥ 1` and `g = gcd(n, p-1)`, the
number of solutions of `x^n = a` modulo `p` is `g` if `a^((p-1)/g) = 1` modulo `p`, and `0` otherwise. (2) For `n = 4` and `p` odd this number is the sum
`1 + (a/p) + b_p`, where `b_p = 0` for `p ≡ 3 mod 4`, and for `p ≡ 1 mod 4` the value `b_p` is `2` if `a` is a fourth power modulo `p`, `-2` if
`a` is a square but not a fourth power, `0` if `a` is not a square. These are the three cases named in D. Loeffler's last
comment. No modular form with coefficients `b_p` is constructed, and the modularity question is left open here.
-/

namespace OMA.S_mo_481819_c2

/-- The number of solutions of `x^n = a` modulo `p`. -/
noncomputable def solutions (n p : ℕ) (a : ℤ) : ℕ := {x : ZMod p | x ^ n = (a : ZMod p)}.ncard

open Classical in
/-- The quartic part `b_p` of the count. -/
noncomputable def quarticPart (p : ℕ) (a : ℤ) : ℤ :=
  if p % 4 = 1 then
    if ∃ y : ZMod p, y ^ 4 = (a : ZMod p) then 2
    else if ∃ y : ZMod p, y ^ 2 = (a : ZMod p) then -2
    else 0
  else 0

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a : ℤ), ¬ (p : ℤ) ∣ a →
    (∀ n : ℕ, 1 ≤ n →
      ((a : ZMod p) ^ ((p - 1) / n.gcd (p - 1)) = 1 → solutions n p a = n.gcd (p - 1)) ∧
      ((a : ZMod p) ^ ((p - 1) / n.gcd (p - 1)) ≠ 1 → solutions n p a = 0)) ∧
    (p ≠ 2 → (solutions 4 p a : ℤ) = 1 + legendreSym p a + quarticPart p a) := by sorry

end OMA.S_mo_481819_c2
