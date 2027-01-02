-- corrects: oeis-a173643
import Mathlib

/-!
# A173643: the odd parts of the numbers (2^m - 2^l - 3*2^k)/9

Source: https://oeis.org/A173643 (name line and the conjecture in the comments).
The entry prints: "Odd part of a(n) is of form [(1/6)*(8^m-(-1)^m-3)*4^k-1]/3, k,m>0."

Correction. Read literally, with k > 0, the claim already fails at the listed term 3,
whose odd part 3 is obtained only from k = 0, m = 2. The exponent of 4 therefore has to
be allowed to vanish. This edition asks for k >= 0 and m > 0. Nothing else is changed.

A172233 consists of the positive numbers 2^m - 2^l - 3*2^k with m > l > k >= 0. The terms
of A173643 are x/9 for those x in A172233 that are divisible by 9. The odd part of a
positive integer y is the odd o with y = 2^e * o. The displayed form is evaluated in ℚ.
-/

namespace OMA.S_oeis_a173643_c2

/-- x is a term of A172233: x > 0 and x = 2^m - 2^l - 3*2^k with m > l > k >= 0. -/
def InA172233 (x : ℕ) : Prop :=
  0 < x ∧ ∃ m l k : ℕ, l < m ∧ k < l ∧ (x : ℤ) = 2 ^ m - 2 ^ l - 3 * 2 ^ k

/-- The odd part o of every term x/9 of A173643 has the form
[(1/6)*(8^m - (-1)^m - 3)*4^k - 1]/3 with k >= 0 and m > 0. -/
theorem main : ∀ x e o : ℕ, InA172233 x → 9 ∣ x → x / 9 = 2 ^ e * o → Odd o →
    ∃ k m : ℕ, 0 < m ∧
      (o : ℚ) = ((1 / 6) * ((8 : ℚ) ^ m - (-1) ^ m - 3) * 4 ^ k - 1) / 3 := by
  sorry

end OMA.S_oeis_a173643_c2
