-- corrects: oeis-a285666
import Mathlib

/-!
# A285666: iterate lengths of the map 00 → 001, 1 → 010, starting with 00

Sources: https://oeis.org/A285666, https://oeis.org/A001590 and https://oeis.org/A001580.
OEIS data are licensed under CC BY-SA 4.0.

The source uses Mathematica StringReplace with disjoint left-to-right matches,
starting at w[0] = 00. Unmatched zeroes are copied. The comment of A285666 reads:
"Conjecture: the number of letters (0's and 1's) in the n-th iterate of the mapping is given
by A001580", and the Mathematica line `Table[StringLength[w[n]], {n, 1, 35}]` lists these
lengths from n = 1 on: 3, 6, 11, 20, 37, 68, ...

What was corrected (review issue #301060, with the confirmations on it): the previous edition
`oeis-a285666` compared the lengths with A001580(n) = 2^n + n^2, which fails at n = 2
(length 6, not 8). The lengths are the terms of A001590 (Tribonacci numbers starting
0, 1, 0, 1, 2, 3, 6, 11, 20, ...), an A-number one digit away from the printed A001580:
the length of the n-th iterate is A001590(n + 4), the offset at which the listed lengths
3, 6, 11, ... appear in A001590. Here the target `2^n + n^2` is replaced by `A001590 (n + 4)`;
`scan`, `word` and the range `1 ≤ n` are unchanged.

Credit: corrected statement: @TataSatyaPratheek (the correction follows the review report of
#301060 and the confirmations there, which identify A001590 as the intended sequence).
-/

namespace OMA.S_oeis_a285666_c2

def scan : List Bool → List Bool
  | false :: false :: xs => [false,false,true] ++ scan xs
  | true :: xs => [false,true,false] ++ scan xs
  | x :: xs => x :: scan xs
  | [] => []

def word : ℕ → List Bool
  | 0 => [false,false]
  | n+1 => scan (word n)

/-- OEIS A001590: a(0) = 0, a(1) = 1, a(2) = 0, a(n) = a(n-1) + a(n-2) + a(n-3). -/
def A001590 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | n+3 => A001590 (n+2) + A001590 (n+1) + A001590 n

theorem main : ∀ n : ℕ, 1 ≤ n → (word n).length = A001590 (n + 4) := by
  sorry

end OMA.S_oeis_a285666_c2
