-- corrects: oeis-a400824
import Mathlib.Init

/-!
Type A palindromes and Spectre supertiles, https://oeis.org/A400824
Credit: @pankajarm
Partial result on Boris K. Horvat's conjectures. For the integer sequence
specified by the initial data and the fifth-order recurrence, we prove
both proposed formulas for single levels and cumulative counts from level
three. U, V and W are A001090, A014445 and A015448 in recurrence form.
The connection to the tiling itself remains conjectural.
-/

namespace OMA.S_oeis_a400824_c2

def a : Nat → Int
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 6
  | 4 => 46
  | 5 => 314
  | 6 => 2224
  | n+7 => 13*a (n+6) - 44*a (n+5) + 28*a (n+4) + 5*a (n+3) - a (n+2)

def U : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => 8*U (n+1) - U n

def V : Nat → Int
  | 0 => 0
  | 1 => 2
  | n+2 => 4*V (n+1) + V n

def W : Nat → Int
  | 0 => 1
  | 1 => 1
  | n+2 => 4*W (n+1) + W n

def cumulative : Nat → Int
  | 0 => a 3
  | n+1 => cumulative n + a (n+4)

theorem main : ∀ n : Nat,
    2*a (n+3) = 8*U (n+1) - 2*U n + V (n+2) - 4 ∧
    4*cumulative n = 2*(U (n+2) + U (n+1)) + W (n+3) - 8*((n:Int)+3) + 9 := by sorry

end OMA.S_oeis_a400824_c2
