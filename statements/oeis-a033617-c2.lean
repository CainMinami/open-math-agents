-- corrects: oeis-a033617
import Mathlib

/-!
OEIS A033617, TSC coordination sequence at T2.
We use Colin Barker's rational generating function (Dec 2015) as the
specification of the sequence. Its numerator, in ascending order, is
[1,2,3,6,8,10,14,16,19,23,24,26,26,24,23,19,16,14,10,8,6,3,2,1].
Its denominator is (1-x)^3 (1+x²+x⁴+x⁶+x⁸) (1+x³+x⁶) (1+x+...+x⁶).
The first 24 coefficients account for the entire numerator. Thereafter
the defining equation is coefficient extraction from the denominator.
-/

namespace OMA.S_oeis_a033617_c2

def a : ℕ → ℤ
  | 0 => 1
  | 1 => 4
  | 2 => 9
  | 3 => 17
  | 4 => 28
  | 5 => 41
  | 6 => 56
  | 7 => 73
  | 8 => 93
  | 9 => 117
  | 10 => 146
  | 11 => 180
  | 12 => 216
  | 13 => 253
  | 14 => 291
  | 15 => 329
  | 16 => 369
  | 17 => 414
  | 18 => 466
  | 19 => 524
  | 20 => 586
  | 21 => 650
  | 22 => 712
  | 23 => 773
  | n + 24 =>
      a (n + 1) - 2 * a (n + 2) + 2 * a (n + 3) - a (n + 4) + a (n + 7) - 3 * a (n + 8) + 4 * a (n + 9) - 4 * a (n + 10) + 2 * a (n + 11) - 2 * a (n + 14) + 4 * a (n + 15) - 4 * a (n + 16) + 3 * a (n + 17) - a (n + 18) + a (n + 21) - 2 * a (n + 22) + 2 * a (n + 23)

/-- N. J. A. Sloane's gfun conjecture of Feb 22, 2018. -/
theorem main : ∀ n : ℕ,
    let z : ℤ := n
    0 =
      (-38 * z ^ 3 - 836 * z ^ 2 - 5367 * z) * a (n + 0)
      + (-76 * z ^ 2 - 798 * z) * a (n + 1)
      + (-38 * z ^ 3 - 912 * z ^ 2 - 6165 * z) * a (n + 2)
      + (-38 * z ^ 3 - 988 * z ^ 2 - 6963 * z) * a (n + 3)
      + (-38 * z ^ 3 - 1064 * z ^ 2 - 7761 * z) * a (n + 4)
      + (-38 * z ^ 3 - 1140 * z ^ 2 - 8559 * z) * a (n + 5)
      + (-76 * z ^ 3 - 2052 * z ^ 2 - 14724 * z) * a (n + 6)
      + (-532 * z ^ 2 - 5586 * z) * a (n + 7)
      + (-76 * z ^ 3 - 2204 * z ^ 2 - 16320 * z) * a (n + 8)
      + (-684 * z ^ 2 - 7182 * z) * a (n + 9)
      + (-684 * z ^ 2 - 7182 * z) * a (n + 10)
      + (-684 * z ^ 2 - 7182 * z) * a (n + 11)
      + (-684 * z ^ 2 - 7182 * z) * a (n + 12)
      + (76 * z ^ 3 + 988 * z ^ 2 + 3552 * z) * a (n + 13)
      + (-532 * z ^ 2 - 5586 * z) * a (n + 14)
      + (76 * z ^ 3 + 1140 * z ^ 2 + 5148 * z) * a (n + 15)
      + (38 * z ^ 3 + 456 * z ^ 2 + 1377 * z) * a (n + 16)
      + (38 * z ^ 3 + 532 * z ^ 2 + 2175 * z) * a (n + 17)
      + (38 * z ^ 3 + 608 * z ^ 2 + 2973 * z) * a (n + 18)
      + (38 * z ^ 3 + 684 * z ^ 2 + 3771 * z) * a (n + 19)
      + (-76 * z ^ 2 - 798 * z) * a (n + 20)
      + (38 * z ^ 3 + 760 * z ^ 2 + 4569 * z) * a (n + 21)
    := by sorry

end OMA.S_oeis_a033617_c2
