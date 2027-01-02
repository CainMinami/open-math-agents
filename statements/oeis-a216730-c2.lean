-- corrects: oeis-a216730
import Mathlib.Init

/-!
Four rotten strings for the curling number process, https://oeis.org/A216730
Credit: @pankajarm
Partial verification of Benjamin Chaffin and N. J. A. Sloane's list.
We test suffix repetitions by reversing the word and comparing repeated
initial blocks. The stopping time before the first one, if finite, is
unique. For each of the first four displayed words we certify its tail
length and a prefix digit giving a shorter tail. No termination claim
is made for general words.
-/

namespace OMA.S_oeis_a216730_c2

def canRepeat (w : List Nat) (k : Nat) : Bool :=
  (List.range w.length).any fun j =>
    let p := j+1
    decide (p*k ≤ w.length) &&
      (w.reverse.take (p*k) == (List.replicate k (w.reverse.take p)).flatten)

def search (w : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if canRepeat w (k+1) then k+1 else search w k

def curl (w : List Nat) := search w w.length

def stops : List Nat → Nat → Bool
  | w, 0 => curl w == 1
  | w, n+1 => if curl w = 1 then false else stops (w ++ [curl w]) n

def shorter (w : List Nat) (d n m : Nat) :=
  (d = 2 ∨ d = 3) ∧ m < n ∧ stops w n = true ∧ stops (d::w) m = true

theorem main :
    (∀ (w : List Nat) (i j : Nat), stops w i = true → stops w j = true → i = j) ∧
    shorter [2,2] 2 2 1 ∧ shorter [3,3,3] 3 2 1 ∧
    shorter [3,2,3,2,3] 2 4 2 ∧ shorter [3,2,3,2,3,2] 2 3 2 := by sorry

end OMA.S_oeis_a216730_c2
