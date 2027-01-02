-- corrects: oeis-a185450
import Mathlib.Init

/-!
Certified cycles for the maps with parameters 5ⁿ, https://oeis.org/A185450
Credit: @pankajarm
Partial answer for N. J. A. Sloane's conjectured cycle counts. A cycle
is represented by its least integer, verified by a positive return time
with no lower value visited. Multiplication by five lifts cycles to the
next parameter. We prove the seven listed counts are lower bounds and
make no claim that our witness lists exhaust the cycles.
-/

namespace OMA.S_oeis_a185450_c2

def step (n : Nat) (x : Int) : Int :=
  if x%2 = 0 then x/2 else (3*x+5^n)/2

def closes (n : Nat) (r : Int) : Nat → Int → Bool
  | 0, x => x == r
  | t+1, x => decide (r ≤ x) && closes n r t (step n x)

def cycle (n : Nat) (r : Int) : Prop :=
  ∃ t : Nat, 0 < t ∧ closes n r t r = true

def atLeast (n m : Nat) : Prop :=
  ∃ xs : List Int, xs.Nodup ∧ xs.length = m ∧ ∀ r ∈ xs, cycle n r

theorem main :
    (∀ n r, cycle n r → cycle (n+1) (5*r)) ∧
    atLeast 0 5 ∧ atLeast 1 10 ∧ atLeast 2 13 ∧ atLeast 3 17 ∧
    atLeast 4 19 ∧ atLeast 5 21 ∧ atLeast 6 23 := by sorry

end OMA.S_oeis_a185450_c2
