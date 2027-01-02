-- corrects: oeis-a339909
import Mathlib.Init

/-!
The multiplicity inequality for Lehmer candidates, https://oeis.org/A339909
Credit: @pankajarm
Partial answer to Antti Karttunen's observation. Every solution of the
Lehmer equation with n > 1 and multiplier greater than one satisfies
Ω(φ(n)) < Ω(n−1). We use the maximal number of nonunit factors as the
definition of Ω, with positive cofactor allowed. The Carmichael condition,
the equivalence with prime counting and existence of solutions are external.
-/

namespace OMA.S_oeis_a339909_c2

def phi (n : Nat) := ((List.range n).filter fun i => Nat.gcd i n == 1).length

def chain : Nat → Nat → Prop
  | 0, m => 0 < m
  | r+1, m => ∃ a b : Nat, 1 < a ∧ m = a*b ∧ chain r b

def bigOmega (m r : Nat) : Prop :=
  chain r m ∧ ∀ k, chain k m → k ≤ r

theorem main : ∀ n y : Nat, 1 < n → 1 < y → y * phi n = n-1 →
    ∃ r s : Nat, bigOmega (phi n) r ∧ bigOmega (n-1) s ∧ r < s := by sorry

end OMA.S_oeis_a339909_c2
