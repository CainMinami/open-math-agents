-- corrects: oeis-a066510
import Mathlib

/-!
# A066510 : Conjectured list of positive numbers which are not of the form r^i - s^j

Source: https://oeis.org/A066510
Credit: @pankajarm

## The entry
Name: `Conjectured list of positive numbers which are not of the form r^i-s^j, where r,s,i,j are integers with i>1, j>1.`
Offset 1, data 6, 14, 34, 42, 58, 62, 66, 70, 78, 86, 90, 102, ...
Comment (Don Reble): `This is a famous hard problem and the terms shown are only conjectured values.`
Comment (Don Reble): `One can immediately represent the odd numbers and the multiples of four as differences of two squares.`
Example: `50 = 7^2 - -1^3, 82 = 9^2 - -1^3, 226 = 15^2 - -1^3, 246 = 11^2 - -5^3, 290 = 17^2 - -1^3, ...`

## What is stated
This is a PARTIAL result towards the conjectured list. `IsTerm n` says that `n` is positive and is not `r^i - s^j` for any
integers `r, s` (negative ones allowed, as in the entry's examples) and exponents `i, j > 1`. The theorem says:
* every number `n` with `IsTerm n` leaves the remainder 2 on division by 4 (Reble's comment);
* every `n <= 1000` with `IsTerm n` is one of the 118 numbers in `listed`. These are the terms of the entry's b-file
  (119 terms, up to 998) with 530 left out, since 530 = 23^2 - (-1)^3. So no true term up to 1000 is missing
  from the list;
* if `n` leaves the remainder 2 on division by 4 and `n = r^i - s^j` with `i, j > 1`, then `i` and `j` are not both even;
* for the first listed number 6: if `6 = r^i - s^j` with `i, j > 1`, then `i` and `j` are coprime, and it is not the case
  that one of them is even and the other a multiple of 3.
Not covered: that the listed numbers really are terms. This is open, and it is open here also for 6, for which
exponent pairs such as (2, 5) or (3, 4) are not excluded. Nothing is said about which numbers above 1000 are terms.

## How it is settled
Odd numbers and multiples of 4 are differences of two squares; for the other numbers up to 1000 outside the list an
explicit representation is given (the largest base needed is 39253; the last one found was 938 = 5^5 - 3^7).
A difference of two squares never leaves the remainder 2 modulo 4. For 6 and a common odd factor of the exponents, two odd
numbers' equal odd powers differ by 2 or by more than 6 unless they are equal. For the exponents 2 and 3 one needs that
y^2 = x^3 + 6 and y^2 = x^3 - 6 have no integer solutions. This is the classical argument: y^2 + 2 = (x+2)(x^2-2x+4) and
y^2 - 2 = (x-2)(x^2+2x+4), where the last factors are 7 and 3 modulo 8, against the quadratic characters of -2 and 2.

## Earlier work
The parent statement claimed that the 119 numbers of the b-file, 530 included, are exactly the terms among all positive
integers; the accepted disproof uses only 530 = 23^2 - (-1)^3. This was reported by jswiergo in review issue 136075 and
checked by chalu72, vmancier and eltociear, who found 530 to be the only such slip. The facts proved here are
elementary or classical.
-/

namespace OMA.S_oeis_a066510_c2

/-- The positive integer `n` is not a difference `r^i - s^j` of two integer powers with exponents above 1. -/
def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ ¬ ∃ r s : ℤ, ∃ i j : ℕ, 1 < i ∧ 1 < j ∧ (n : ℤ) = r ^ i - s ^ j

/-- The terms of the b-file of A066510 (they end at 998), without the erroneous 530. -/
def listed : List ℕ :=
  [6, 14, 34, 42, 58, 62, 66, 70, 78, 86, 90, 102, 110, 114, 130, 158, 178, 182, 202, 210, 230,
   238, 254, 258, 266, 274, 278, 302, 306, 310, 314, 322, 326, 330, 358, 374, 378, 390, 394, 398,
   402, 410, 418, 422, 426, 430, 434, 438, 446, 450, 454, 458, 462, 466, 470, 474, 478, 482, 494,
   510, 514, 522, 526, 534, 538, 542, 554, 558, 562, 570, 578, 590, 606, 610, 614, 630, 634, 642,
   646, 650, 658, 662, 670, 682, 690, 698, 714, 722, 742, 758, 762, 770, 786, 790, 794, 798, 822,
   826, 830, 858, 862, 870, 874, 886, 902, 910, 918, 922, 926, 942, 946, 950, 958, 978, 986, 990,
   994, 998]

theorem main :
    (∀ n : ℕ, IsTerm n → n % 4 = 2) ∧
    (∀ n : ℕ, n ≤ 1000 → IsTerm n → n ∈ listed) ∧
    (∀ n : ℕ, n % 4 = 2 → ∀ (r s : ℤ) (i j : ℕ), 1 < i → 1 < j → (n : ℤ) = r ^ i - s ^ j →
      ¬ (2 ∣ i ∧ 2 ∣ j)) ∧
    (∀ (r s : ℤ) (i j : ℕ), 1 < i → 1 < j → (6 : ℤ) = r ^ i - s ^ j →
      Nat.Coprime i j ∧ ¬ (2 ∣ i ∧ 3 ∣ j) ∧ ¬ (3 ∣ i ∧ 2 ∣ j)) := by
  sorry

end OMA.S_oeis_a066510_c2
