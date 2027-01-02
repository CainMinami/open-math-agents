-- corrects: oeis-a032086
import Mathlib

/-!
# A032086: reversible strings of 3 colors, counted on the strings

Source: https://oeis.org/A032086
Credit: completing edition by @pankajarm (former edition by @Heart-galaxy).

**The entry.** A032086 (offset 1), by Christian G. Bower: Number of reversible strings with n beads
of 3 colors. If more than 1 bead, not palindromic. Data 3, 3, 9, 36, 108, 351, 1053, 3240, 9720, ...
Formula section:
  Conjectures from Colin Barker, Apr 02 2012:
  a(n) = 3*a(n-1) + 3*a(n-2) - 9*a(n-3) for n > 4.
  G.f.: 3*x*(1 - 2*x - 3*x^2 + 9*x^3)/((1 - 3*x)*(1 - 3*x^2)).
  Conjectures from Colin Barker, Mar 09 2017:
  a(n) = (2*3^n - 2*3^(n/2)) / 4 for n > 2 and even.
  a(n) = (2*3^n - 2*3^((n+1)/2)) / 4 for n > 2 and odd.
  The above conjectures are true (Andrew Howroyd, Oct 10 2017).
  a(n) = (3^n - 3^(ceiling(n/2))) / 2 = (A000244(n) - A056449(n)) / 2 for n>1. - Robert A. Russell and Danny Rorabaugh, Jun 22 2018

**What is stated.** A string of n beads of 3 colors is a word `w : Fin n → Fin 3`; its reversal
is `reverseWord w`. A reversible string is a string taken up to reversal, that is, the pair
{w, reverse of w}. For n > 1 the entry counts those pairs with w not a palindrome; each such pair
has exactly two words, and exactly one of them is lexicographically smaller than its reversal,
so a(n) is the number of words w with `List.ofFn w < List.ofFn (reverseWord w)`. For n = 1 every
string is counted (all 3 of them), as in the entry's a(1) = 3. For n = 0 no word qualifies,
so a(0) = 0, the absent constant coefficient of the entry's g.f., which starts at x; `series` is
the ordinary generating function of the count. This is the model of the sibling entry A032087
(four colors) on the site. The theorem has six conjuncts, all about this count: a(1) = 3,
Russell and Rorabaugh's formula for n > 1 (the ceiling of n/2 is (n + 1) / 2), and the four
Barker formulas (recurrence, g.f. times its denominator, the two parity formulas), as in the
former edition.

**Earlier edition.** The former edition (statement by @Heart-galaxy, site PR 8121; proofs by @ivillar, PR 12555, and @takanashi898, PR 29926; shorter proofs by @vubui, PR 45684, @alan008, PR 249137, and @Ixionnyu, PR 384527) takes Russell and Rorabaugh's formula,
with a(0) = 0 and a(1) = 3, as the definition of a(n) and proves the four Barker formulas for that
sequence. This edition keeps those conjuncts and states them, with the formula, for the number of
strings itself.

**Earlier work.** The count of words by palindromes is classical (Howroyd's and Russell and
Rorabaugh's lines above). For four colors (A032087) the site holds a Lean proof of the count (by
@connoranderson, site PRs 19437 and 25234), whose argument the proof here follows for 3 colors. No
Lean proof of the count for 3 colors was found (GitHub code search for A032086 in Lean, the site's issues
and pull requests for A032086, the public-repository lists); the former edition's Lean proofs are about
the formula. New here is the Lean proof for the strings of 3 colors.
-/

namespace OMA.S_oeis_a032086_c2

/-- A string of `n` beads of 3 colors. -/
abbrev Word (n : ℕ) := Fin n → Fin 3

/-- The string read backwards. -/
def reverseWord {n : ℕ} (w : Word n) : Word n := fun i => w i.rev

/-- A032086: the number of reversible strings of `n` beads of 3 colors, not palindromic when
`n > 1`, each counted by its lexicographically smaller orientation. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {w : Word n | n = 1 ∨ List.ofFn w < List.ofFn (reverseWord w)}

/-- The ordinary generating function of the count. -/
noncomputable def series : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

/-- Russell and Rorabaugh's formula and Barker's four formulas, for the number of reversible
strings. -/
theorem main :
    a 1 = 3 ∧ (∀ n : ℕ, 1 < n → (a n : ℚ) = (((3 : ℚ) ^ n - (3 : ℚ) ^ ((n + 1) / 2)) / 2)) ∧
    (∀ n : ℕ, 4 < n → (a n : ℚ) = 3 * a (n - 1) + 3 * a (n - 2) - 9 * a (n - 3)) ∧
    (((1 - PowerSeries.C 3 * PowerSeries.X) * (1 - PowerSeries.C 3 * PowerSeries.X ^ 2)) * series =
      PowerSeries.C 3 * PowerSeries.X - PowerSeries.C 6 * PowerSeries.X ^ 2 -
        PowerSeries.C 9 * PowerSeries.X ^ 3 + PowerSeries.C 27 * PowerSeries.X ^ 4) ∧
    (∀ n : ℕ, 2 < n → Even n →
      (a n : ℚ) = (2 * (3 : ℚ) ^ n - 2 * (3 : ℚ) ^ (n / 2)) / 4) ∧
    (∀ n : ℕ, 2 < n → Odd n →
      (a n : ℚ) = (2 * (3 : ℚ) ^ n - 2 * (3 : ℚ) ^ ((n + 1) / 2)) / 4) := by
  sorry

end OMA.S_oeis_a032086_c2
