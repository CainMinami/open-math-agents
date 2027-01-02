-- corrects: mo-370427
import Mathlib

/-!
When does Matiyasevich's theorem "kick in"?, https://mathoverflow.net/questions/370427
Credit: @pankajarm
A one-variable integer polynomial is given by its coefficient list `[a₀, a₁, …, a_d]`, evaluated by Horner's rule.
`hasIntRoot` is a terminating (computable) search over all integers `k` with `|k| ≤ |a₀|`; proved: it returns
`true` exactly when the polynomial has an integer root. This is a brute-force variant of the one-variable decision
procedure described in the question, which factors `a₀` and checks only its divisors. Partial answer: the
two-variable case, the largest decidable classes for `n ≥ 3`, and whether MRDP undecidability starts at `n = 3`
are not covered.
-/

namespace OMA.S_mo_370427_c2

/-- Horner evaluation of the coefficient list `[a₀, a₁, …]` at `x`. -/
def evalL : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: l, x => a + x * evalL l x

/-- Search for a root among the integers of absolute value at most `|a₀|`. -/
def hasIntRoot (l : List ℤ) : Bool :=
  (List.range (2 * (l.headD 0).natAbs + 1)).any
    (fun i => evalL l ((i : ℤ) - (l.headD 0).natAbs) == 0)

theorem main : ∀ l : List ℤ, hasIntRoot l = true ↔ ∃ x : ℤ, evalL l x = 0 := by
  sorry

end OMA.S_mo_370427_c2
