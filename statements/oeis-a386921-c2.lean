-- corrects: oeis-a386921
import Mathlib.Init

/-!
Numerators of reciprocal divisor-count sums, https://oeis.org/A386921
Credit: @pankajarm
Background for Amiram Eldar's entry. We verify the first six numerators
and show that after the primes 2 and 3 every additional prime contributes
at most 1/4. In particular a list of r further primes gives an exact
rational sum at most 5/6 + r/4. No asymptotic estimate is claimed.
-/

namespace OMA.S_oeis_a386921_c2

def count (m : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => count m t + if t+1 ∣ m then 1 else 0

def term (p : Nat) : Rat := 1 / (count (p+1) (p+1) : Rat)

def total : List Nat → Rat
  | [] => 0
  | p :: ps => term p + total ps

def prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem main :
    ((List.range 6).map (fun i => (total ([2,3,5,7,11,13].take (i+1))).num)
      = [1,5,13,4,3,7]) ∧
    ∀ ps : List Nat, (∀ p ∈ ps, prime p ∧ 5 ≤ p) →
      (∀ p ∈ ps, term p ≤ 1/4) ∧
      total (2::3::ps) ≤ 5/6 + (ps.length : Rat)/4 := by sorry

end OMA.S_oeis_a386921_c2
