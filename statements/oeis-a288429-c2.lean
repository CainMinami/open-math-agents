-- corrects: oeis-a288429
import Mathlib

/-!
# OEIS A288429: word lengths under the mapping 00->0101, 10->100 of A288426

Source: https://oeis.org/A288429 and https://oeis.org/A288426 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the recurrence and the word iteration are those of the
former edition (formalization by @blakestone-x).

A288429 (offset 0): "a(n) = 2*a(n-1) - a(n-2) + a(n-3) - a(n-4), where a(0) = 2, a(1) = 4,
a(2) = 5, a(3) = 6." Data: 2, 4, 5, 6, 9, 13, 18, 26, 38, 55, 80, 117, ...
Comment: "Conjecture:  a(n) is the number of letters (0's and 1's) in the n-th iteration of the
mapping 00->0101, 1->100, starting with 00; see A288426."
A288426: "Fixed point of the mapping 00->0101, 10->100, starting with 00." Its iterates are
00, 0101, 01001, 010001, 010001011, 0100010110011. Its program is
w[n_] := StringReplace[w[n - 1], {"00" -> "0101", "10" -> "100"}], followed by the line
Table[StringLength[w[n]], {n, 1, 35}] (* A288429 conjectured *).

Conventions. Letters are Booleans, false for 0 and true for 1. One pass reads the old word from
left to right, as StringReplace does: where the next two letters are 00 or 10 they are replaced
and the reading goes on after them; otherwise one letter is copied. word n is the n-th iterate
of 00, and a(n) is `reference n`, defined by the recurrence of the entry.

What changed. The comment of A288429 prints the second rule as 1->100. With that rule the
second iterate has 8 letters, not a(2) = 5, and the former edition, which followed the printed
rule, was refuted. The entry sends the reader to A288426, whose name, iterates and program all
use 10->100, and whose program carries the conjecture itself. This edition uses 10->100, the
misprint named by the project's review of the former edition. Nothing else changes.
Check: the iterates listed above have 2, 4, 5, 6, 9, 13 letters.
-/

namespace OMA.S_oeis_a288429_c2

/-- a(n) of A288429, by its recurrence. -/
def reference : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | n+4 => 2 * reference (n+3) - reference (n+2) + reference (n+1) - reference n

/-- One pass of the mapping 00->0101, 10->100, reading from left to right. -/
def rewrite : List Bool → List Bool
  | false :: false :: w => [false, true, false, true] ++ rewrite w
  | true :: false :: w => [true, false, false] ++ rewrite w
  | b :: w => b :: rewrite w
  | [] => []

/-- The n-th iterate, starting with 00. -/
def word : ℕ → List Bool
  | 0 => [false, false]
  | n+1 => rewrite (word n)

/-- The conjecture of A288429 with the rule 10->100 of A288426: the n-th iterate has a(n)
letters. -/
theorem main : ∀ n : ℕ, ((word n).length : ℤ) = reference n := by
  sorry

end OMA.S_oeis_a288429_c2
