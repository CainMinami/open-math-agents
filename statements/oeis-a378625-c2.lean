-- corrects: oeis-a378625
import Mathlib.Init

/-!
First divisible decimal segment, https://oeis.org/A378625
Credit: @pankajarm
Construction following Simon R Blow's search. For any stream of decimal
digits and finite search bound, scan reports the shortest nonempty initial
segment divisible by n or certifies there is none up to the bound. For the
supplied first eighteen fractional digits of π, the first hit for six has
length eighteen. The digit data are inputs. No infinite existence claim is made.
-/

namespace OMA.S_oeis_a378625_c2

def value (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 10 * value d k + d k

def scan (d : Nat → Nat) (n : Nat) : Nat → Option Nat
  | 0 => none
  | k+1 =>
    match scan d n k with
    | some i => some i
    | none => if value d (k+1) % n = 0 then some (k+1) else none

def digits (i : Nat) : Nat :=
  [1,4,1,5,9,2,6,5,3,5,8,9,7,9,3,2,3,8][i]?.getD 0

theorem main :
    (∀ (d : Nat → Nat) (n k : Nat),
      match scan d n k with
      | none => ∀ j, 0 < j → j ≤ k → value d j % n ≠ 0
      | some i => 0 < i ∧ i ≤ k ∧ value d i % n = 0 ∧
          ∀ j, 0 < j → j < i → value d j % n ≠ 0) ∧
    scan digits 6 18 = some 18 ∧ value digits 18 = 141592653589793238 := by sorry

end OMA.S_oeis_a378625_c2
