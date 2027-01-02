-- corrects: oeis-a088753
import Mathlib.Init

/-!
Reverse-and-add at the first candidate, https://oeis.org/A088753
Credit: @pankajarm
The parent checked membership in its own list. We instead test
M. F. Hasler’s reverse-and-add examples in Klaus Brockhaus’s entry.
Every start below 196 reaches a palindrome in the next 24 steps, while
196 avoids one over that horizon. The orbits of 196 and 295 agree
from the first step onward at the same times. We make no infinite
avoidance or disjointness claim.
-/

namespace OMA.S_oeis_a088753_c2

def revAux : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | k+1, x, a => if x = 0 then a else revAux k (x/10) (10*a+x%10)

def rev (x : Nat) := revAux x x 0

def step (x : Nat) := x + rev x

def run (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => run (step x) t

def reaches (k x : Nat) := ∃ t : Nat, 0 < t ∧ t ≤ k ∧ rev (run x t) = run x t

theorem main :
    (∀ n : Nat, n < 196 → reaches 24 n) ∧ ¬reaches 24 196 ∧
    step 196 = 887 ∧ (∀ t : Nat, run 196 (t+1) = run 295 (t+1)) := by sorry

end OMA.S_oeis_a088753_c2
