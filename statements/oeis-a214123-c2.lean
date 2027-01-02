-- corrects: oeis-a214123
import Mathlib.Init

/-!
Runs of two ones and twin primes, https://oeis.org/A214123
Credit: @pankajarm
Carl R. White's fencepost observation, in both directions. We express
the least positive multiplier by a predicate. One is minimal exactly
when 2n−1 is prime. Consecutive ones occur arbitrarily far out exactly
when twin primes do. Neither unboundedness claim is assumed as a fact.
-/

namespace OMA.S_oeis_a214123_c2

def prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def least (n k : Nat) := 0 < k ∧ prime (n+k*(n-1)) ∧
    ∀ j, 0 < j → prime (n+j*(n-1)) → k ≤ j

theorem main :
    (∀ n : Nat, 2 ≤ n → (least n 1 ↔ prime (2*n-1))) ∧
    (∀ p : Nat, prime p → 2 < p → least ((p+1)/2) 1) ∧
    ((∀ B : Nat, ∃ p, B < p ∧ prime p ∧ prime (p+2)) ↔
     (∀ B : Nat, ∃ n, B < n ∧ 2 ≤ n ∧ least n 1 ∧ least (n+1) 1)) := by sorry

end OMA.S_oeis_a214123_c2
