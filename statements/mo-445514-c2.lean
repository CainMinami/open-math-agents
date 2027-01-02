-- corrects: mo-445514
import Mathlib.Init

/-!
An interleaving interpretation of the Hadamard product, https://mathoverflow.net/questions/445514
Credit: @pankajarm
Partial answer to Tom Copeland's question. For a list of block sizes,
count interleavings recursively by choosing the first of two lists, then
inserting each successive block. This count is the multiplier M in the question.
Weighting a coefficient N by this count gives the unique coefficient P
satisfying the divided-power normalization. No geometry is asserted.
-/

namespace OMA.S_mo_445514_c2

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

def interleave : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | a + 1, b + 1 => interleave a (b + 1) + interleave (a + 1) b

def shuffles : List Nat → Nat
  | [] => 1
  | a :: t => interleave a t.sum * shuffles t

def divisor : List Nat → Nat
  | [] => 1
  | a :: t => fac a * divisor t

theorem main : ∀ (s : List Nat) (N P : Nat),
    divisor s * shuffles s = fac s.sum ∧
    (divisor s * P = fac s.sum * N ↔ P = shuffles s * N) := by sorry

end OMA.S_mo_445514_c2
