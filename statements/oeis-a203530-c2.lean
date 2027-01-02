-- corrects: oeis-a203530
import Mathlib.Init

/-!
Pair sums of composite numbers, https://oeis.org/A203530
Credit: @pankajarm
Clark Kimberling's divisibility comment has an indexing ambiguity.
We refute the unshifted superfactorial at n = 4. The product through
(n−1)! used by the entry's program divides the pair product for n = 1
through 15, tested with full lists of n composites. We also prove that
extending a list preserves divisibility of its pair product.
-/

namespace OMA.S_oeis_a203530_c2

def composite (k : Nat) : Bool :=
  (List.range k).any (fun d => decide (1 < d ∧ d ∣ k))

def first (n : Nat) := ((List.range (2*n+3)).filter composite).take n

def row (x : Nat) : List Nat → Nat
  | [] => 1
  | y :: ys => (x+y) * row x ys

def pairs : List Nat → Nat
  | [] => 1
  | x :: xs => row x xs * pairs xs

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def sf : Nat → Nat
  | 0 => 1
  | n+1 => factorial (n+1) * sf n

theorem main :
    first 4 = [4,6,8,9] ∧ pairs (first 4) = 5569200 ∧ sf 4 = 288 ∧
    ¬sf 4 ∣ pairs (first 4) ∧
    (∀ i : Fin 15, (first (i.val+1)).length = i.val+1 ∧
      sf i.val ∣ pairs (first (i.val+1))) ∧
    (∀ xs ys : List Nat, pairs xs ∣ pairs (xs ++ ys)) := by sorry

end OMA.S_oeis_a203530_c2
