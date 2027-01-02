-- corrects: mo-323072
import Mathlib.Init

/-!
The index needed for an exponential discriminant bound, https://mathoverflow.net/questions/323072
Credit: @pankajarm
Background on Vesselin Dimitrov's trinomial example. Taking the displayed
absolute discriminant formula for X^d − X − 1 as input, we bound it between
(d−1)^d and 2d^d. If it equals a field discriminant D times a squared index
and D ≤ C^d, then (d−1)^d ≤ C^d times that squared index. In particular,
when d > C+1 the index cannot be one. This is an arithmetic obstruction for
that family only, with no estimate of the least field discriminant.
-/

namespace OMA.S_mo_323072_c2

def delta (d : Nat) : Nat :=
  if d % 2 = 0 then d^d + (d-1)^(d-1) else d^d - (d-1)^(d-1)

theorem main : ∀ d : Nat, 2 ≤ d →
    (d-1)^d ≤ delta d ∧ delta d < 2*d^d ∧
    ∀ C D i : Nat, delta d = D * i^2 → D ≤ C^d →
      (d-1)^d ≤ C^d * i^2 ∧ (C+1 < d → 1 < i) := by sorry

end OMA.S_mo_323072_c2
