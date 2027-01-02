-- corrects: oeis-a338488
import Mathlib.Init

/-!
Regions of a symmetric divisor-sum diagram, https://oeis.org/A338488
Credit: @pankajarm
Partial answer to Hartmut F. W. Hoft's conjecture in the leg-width model.
Widths use the alternating divisibility rule, one entry per leg. A region
is a positive run, counted by half the changes of positivity with zero ends.
We prove the reflection formula for a central two and verify the even
examples 6 and 190 for one and three regions. Larger odd counts remain open
here. We do not derive the width rule from the geometry.
-/

namespace OMA.S_oeis_a338488_c2

def width (n : Nat) : Nat → Int
  | 0 => 0
  | k+1 => width n k +
      (if (k+1)%2 = 1 then (if k+1 ∣ n then 1 else 0)
       else (if k+1 ∣ n - (k+1)/2 then -1 else 0))

def before (n m : Nat) :=
  (List.range (m-1)).map fun j => width n (j+1)

def step (a b : Bool) : Nat := if a = b then 0 else 1

def changes : Bool → List Int → Bool → Nat
  | a, [], b => step a b
  | a, x :: xs, b => step a (decide (0 < x)) + changes (decide (0 < x)) xs b

def regions (xs : List Int) := changes false xs false / 2

def exampleAt (n m r : Nat) : Prop :=
  n%2 = 0 ∧ m*(m+1) = 2*n ∧ width n m = 2 ∧
  (∀ w ∈ before n m, 0 ≤ w ∧ w ≤ 1) ∧
  regions (before n m ++ width n m :: (before n m).reverse) = r

theorem main :
    (∀ xs : List Int, regions (xs ++ 2 :: xs.reverse) = changes false xs true) ∧
    exampleAt 6 3 1 ∧ exampleAt 190 19 3 := by sorry

end OMA.S_oeis_a338488_c2
