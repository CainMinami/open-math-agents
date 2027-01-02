-- corrects: mo-127878
import Mathlib.Init

/-!
Cogrowth at the critical exponent, https://mathoverflow.net/questions/127878
Credit: @pankajarm
Partial answer for the cyclic quotient of order d of the free group of rank
one. We model each positive sphere by the signed integers n and −n and test
membership in dℤ. At the amenable critical value 2k − 1 = 1 from the question,
the partial sum through n is exactly 1 + 2 floor(n/d) and tends to infinity.
This does not compute the critical exponent or treat higher ranks.
-/

namespace OMA.S_mo_127878_c2

def sphere (d n : Nat) : Nat :=
  [(n : Int), -(n : Int)].countP (fun z => decide ((d : Int) ∣ z))

def through (d : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => through d n + sphere d (n+1)

theorem main : ∀ d : Nat, 0 < d →
    (∀ n, through d n = 1 + 2 * (n / d)) ∧
    (∀ B : Nat, ∃ N : Nat, ∀ n, N ≤ n → B < through d n) := by sorry

end OMA.S_mo_127878_c2
