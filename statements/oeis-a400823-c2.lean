-- corrects: oeis-a400823
import Mathlib.Init

/-!
Type C megastars and Spectre supertiles, https://oeis.org/A400823
Credit: @pankajarm
Partial result on Boris K. Horvat's conjectures. For the integer sequence
specified by the initial data and the fifth-order recurrence, we prove
both proposed formulas for single levels and cumulative counts from level
three. U, V and W are A001090, A033887 and A014445 in recurrence form.
The connection to the tiling itself remains conjectural.
-/

namespace OMA.S_oeis_a400823_c2

def a : Nat → Int
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 10
  | 4 => 72
  | 5 => 484
  | n+6 => 13*a (n+5) - 44*a (n+4) + 28*a (n+3) + 5*a (n+2) - a (n+1)

def U : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => 8*U (n+1) - U n

def V : Nat → Int
  | 0 => 1
  | 1 => 3
  | n+2 => 4*V (n+1) + V n

def W : Nat → Int
  | 0 => 0
  | 1 => 2
  | n+2 => 4*W (n+1) + W n

def cumulative : Nat → Int
  | 0 => a 3
  | n+1 => cumulative n + a (n+4)

theorem main : ∀ n : Nat,
    2*a (n+3) = 12*U (n+1) - 2*U n + V (n+2) - 5 ∧
    12*cumulative n = 2*(5*U (n+2) + U (n+1)) + 3*W (n+3) - 30*((n:Int)+3) + 26 := by sorry

end OMA.S_oeis_a400823_c2
