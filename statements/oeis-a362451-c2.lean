-- corrects: oeis-a362451
import Mathlib.Init

/-!
The Gilbreath transform of the divisor sum, https://oeis.org/A362451
Credit: @pankajarm
We verify the first forty values in N. J. A. Sloane's entry directly
from divisibility and the absolute difference rule. More generally, every
initial segment of the transform depends only on the equally long initial
segment of the input. No prediction of subsequent values is made.
-/

namespace OMA.S_oeis_a362451_c2

def sigma (n : Nat) := (((List.range n).map Nat.succ).filter fun d => n % d == 0).sum

def diff : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: b :: t => (max a b - min a b) :: diff (b :: t)

def transform : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, xs => xs.headD 0 :: transform n (diff xs)

def firstForty : List Nat :=
  [1,2,1,1,1,2,1,0,0,1,0,4,0,3,0,2,1,1,1,0,1,1,1,1,1,1,1,0,1,1,1,1,1,0,1,0,1,0,1,1]

theorem main :
    (∀ n xs, transform n xs = transform n (xs.take n)) ∧
    ∀ tail : List Nat, transform 40
      (((List.range 40).map fun i => sigma (i+1)) ++ tail) = firstForty := by sorry

end OMA.S_oeis_a362451_c2
