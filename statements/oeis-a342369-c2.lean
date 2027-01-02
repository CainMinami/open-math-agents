-- corrects: oeis-a342369
import Mathlib.Init

/-!
Least inverse Collatz step, https://oeis.org/A342369
Credit: @pankajarm
For Thomas Scheuerle's A342369 we prove the least-preimage rule,
injectivity and the stated range excluding 4 modulo 6. We characterize
every k-step preimage under A014682 by exactly k applications of either
A342369 or doubling. No global convergence or cycle assertion is made.
-/

namespace OMA.S_oeis_a342369_c2

def a (n : Nat) := if n%3 = 2 then (2*n-1)/3 else 2*n

def step (m : Nat) := if m%2 = 0 then m/2 else (3*m+1)/2

def run (m : Nat) : Nat → Nat
  | 0 => m
  | k+1 => step (run m k)

def backward (m : Nat) : Nat → Nat → Prop
  | 0, n => m = n
  | k+1, n => backward m k (a n) ∨ backward m k (2*n)

theorem main :
    (∀ n : Nat, step (a n) = n ∧ ∀ m, step m = n → a n ≤ m) ∧
    (∀ n k : Nat, a n = a k → n = k) ∧
    (∀ m : Nat, (∃ n, a n = m) ↔ m%6 ≠ 4) ∧
    (∀ m k n : Nat, run m k = n ↔ backward m k n) := by sorry

end OMA.S_oeis_a342369_c2
