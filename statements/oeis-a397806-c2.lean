-- corrects: oeis-a397806
import Mathlib.Init

/-!
A sharp three-element bound for Gaston's algorithm, https://oeis.org/A397806
Credit: @pankajarm
Partial answer to Romain Malécot's entry. For three distinct rational
numbers in [0,1) we enumerate the six possible input orders for a prescribed
output. At most five give that output, and a sorted triple attains five.
This covers length three in the rational model only.
-/

namespace OMA.S_oeis_a397806_c2

def insertThird (x y z : Rat) : List Rat :=
  if z < 1/3 then [z,x,y] else if z < 2/3 then [x,z,y] else [x,y,z]

def run (x y z : Rat) : List Rat :=
  if y < 1/2 then insertThird y x z else insertThird x y z

def outputs (x y z : Rat) : List (List Rat) :=
  [run x y z, run x z y, run y x z, run y z x, run z x y, run z y x]

def valid (x y z : Rat) : Prop :=
  (0 ≤ x ∧ x < 1) ∧ (0 ≤ y ∧ y < 1) ∧ (0 ≤ z ∧ z < 1) ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem main :
    (∀ x y z, valid x y z → (outputs x y z).count [x,y,z] ≤ 5) ∧
    (∃ x y z, valid x y z ∧ x < y ∧ y < z ∧
      (outputs x y z).count [x,y,z] = 5) := by sorry

end OMA.S_oeis_a397806_c2
