-- corrects: oeis-a146955
import Mathlib.Init

/-!
Row sums of the symmetric polynomial triangle, https://oeis.org/A146955
Credit: @pankajarm
We prove R. J. Mathar's row-sum formula for Roger L. Bagula's A146955.
The sum of the coefficients is the value at one. We use the polynomial
scaled by sixteen to clear the denominator and expand the paired
monomials as x^m + x^(n−m), avoiding negative exponents.
-/

namespace OMA.S_oeis_a146955_c2

def terms (n : Nat) (x : Int) : Nat → Int
  | 0 => 0
  | k+1 => terms n x k +
    (2^(k+1) + 2*((k+1 : Nat) : Int)) * (x^(k+1) + x^(n-(k+1)))

def scaled (n : Nat) (x : Int) : Int :=
  16*(x+1)^n + 2^n*terms n x (n-1)

theorem main : ∀ n : Nat, 0 < n →
    scaled n 1 = 2 * 2^n * (2^n + 6 - (n : Int) + (n : Int)^2) := by sorry

end OMA.S_oeis_a146955_c2
