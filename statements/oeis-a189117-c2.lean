-- corrects: oeis-a189117
import Mathlib.Init

/-!
A finite bound for perfect-power gaps with shared exponents, https://oeis.org/A189117
Credit: @pankajarm
Partial answer for T. D. Noe's fixed-gap sequence. If two positive perfect
powers at gap n > 0 have exponents with a common divisor greater than one,
their lower member m satisfies 4m < n². This includes all consecutive pairs
with that restriction. Adjacency is unnecessary for the bound. The coprime
exponent case of the finiteness question remains outside this result.
-/

namespace OMA.S_oeis_a189117_c2

theorem main : ∀ a b e f n : Nat, 0 < a → 0 < b → 2 ≤ e → 2 ≤ f →
    0 < n → b^f = a^e+n → 1 < Nat.gcd e f → 4*a^e < n^2 := by sorry

end OMA.S_oeis_a189117_c2
