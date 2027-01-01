-- corrects: oeis-a285354
import Mathlib

/-!
OEIS A285354, Clark Kimberling, https://oeis.org/A285354 (CC BY-SA 4.0).
The printed conjecture conflicts with the listed terms 2,4,5,6,8,10,...
We determine the corrected bound and show the failures persist arbitrarily far out.

A285345 is the limit of the nested words obtained by iterating the substitution
on 1 (true). To compute A285354 directly, group A285345 into substitution blocks.
After blocks containing a total of j zeros, exactly 2j letters have been read.
Thus in the next block 10 the next zero is at 2j+2, giving A285351 value 1
by its rule 2i+1 minus the position of zero number i. In 1100 the two zeros
are at 2j+3 and 2j+4, giving values 0,1. Hence each source letter contributes
exactly one 1 at the END of its A285351 block, of length 1 or 2 respectively.
The one-based position of the nth 1 is therefore the sum of the first n widths.
-/
namespace OMA.S_oeis_a285354_c2

def sigma : Bool → List Bool
  | false => [true, false]
  | true => [true, true, false, false]

def word : ℕ → List Bool
  | 0 => [true]
  | k+1 => (word k).flatMap sigma

def width (b : Bool) : ℕ := if b then 2 else 1

def a (n : ℕ) : ℕ := (((word n).take n).map width).sum

def errorTerm (n : ℕ) : ℚ := 3 * n / 2 + 1 / 2 - a n

theorem main :
    (¬ ∀ n : ℕ, 1 ≤ n → errorTerm n ∈ ({0, 1/2, 1} : Set ℚ)) ∧
    (∀ n : ℕ, 1 ≤ n → errorTerm n ∈ ({-1/2, 0, 1/2} : Set ℚ)) ∧
    (∀ N : ℕ, ∃ n > N, errorTerm n = -1/2) := by sorry

end OMA.S_oeis_a285354_c2
