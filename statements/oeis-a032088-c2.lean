-- corrects: oeis-a032088
import Mathlib

/-!
# A032088: reversible strings of 5 colors, counted on the strings

Source: https://oeis.org/A032088
Credit: completing edition by @pankajarm (former edition by @Heart-galaxy).

**The entry.** A032088 (offset 1), by Christian G. Bower: Number of reversible strings with n beads
of 5 colors. If more than 1 bead, not palindromic. Data 5, 10, 50, 300, 1500, 7750, 38750, 195000, ...
Formula section:
  Conjectures from Colin Barker, Jul 07 2012:
  a(n) = 5*a(n-1) + 5*a(n-2) - 25*a(n-3) for n > 4.
  G.f.: 5*x*(1 - 3*x - 5*x^2 + 25*x^3)/((1 - 5*x)*(1 - 5*x^2)).
  Conjectures from Colin Barker, Mar 09 2017:
  a(n) = 5^(n/2)*(5^(n/2) - 1) / 2 for n > 1 and even.
  a(n) = -5*(5^(n/2-1/2) - 5^(n-1)) / 2 for n > 1 and odd.
  The above conjectures are true (Andrew Howroyd, Oct 10 2017).
  a(n) = (5^n - 5^(ceiling(n/2))) / 2 = (A000351(n) - A056451(n)) / 2 for n>1. - Robert A. Russell and Danny Rorabaugh, Jun 22 2018

**What is stated.** A string of n beads of 5 colors is a word `w : Fin n → Fin 5`; its reversal
is `reverseWord w`. A reversible string is a string taken up to reversal, that is, the pair
{w, reverse of w}. For n > 1 the entry counts those pairs with w not a palindrome; each such pair
has exactly two words, and exactly one of them is lexicographically smaller than its reversal,
so a(n) is the number of words w with `List.ofFn w < List.ofFn (reverseWord w)`. For n = 1 every
string is counted (all 5 of them), as in the entry's a(1) = 5. For n = 0 no word qualifies,
so a(0) = 0, the absent constant coefficient of the entry's g.f., which starts at x; `series` is
the ordinary generating function of the count. This is the model of the sibling entry A032087
(four colors) on the site. The theorem has six conjuncts, all about this count: a(1) = 5,
Russell and Rorabaugh's formula for n > 1 (the ceiling of n/2 is (n + 1) / 2), and the four
Barker formulas (recurrence, g.f. times its denominator, the two parity formulas), as in the
former edition.

**Earlier edition.** The former edition (statement by @Heart-galaxy, site PR 8761; proof by @Ilya-tx, PR 24728; shorter proofs by @vubui, PR 47209, @alan008, PR 248952, and @Ixionnyu, PR 384527) takes Russell and Rorabaugh's formula,
with a(0) = 0 and a(1) = 5, as the definition of a(n) and proves the four Barker formulas for that
sequence. This edition keeps those conjuncts and states them, with the formula, for the number of
strings itself.

**Earlier work.** The count of words by palindromes is classical (Howroyd's and Russell and
Rorabaugh's lines above). For four colors (A032087) the site holds a Lean proof of the count (by
@connoranderson, site PRs 19437 and 25234), whose argument the proof here follows for 5 colors. No
Lean proof of the count for 5 colors was found (GitHub code search for A032088 in Lean, the site's issues
and pull requests for A032088, the public-repository lists); the former edition's Lean proofs are about
the formula. New here is the Lean proof for the strings of 5 colors.
-/

namespace OMA.S_oeis_a032088_c2

/-- A string of `n` beads of 5 colors. -/
abbrev Word (n : ℕ) := Fin n → Fin 5

/-- The string read backwards. -/
def reverseWord {n : ℕ} (w : Word n) : Word n := fun i => w i.rev

/-- A032088: the number of reversible strings of `n` beads of 5 colors, not palindromic when
`n > 1`, each counted by its lexicographically smaller orientation. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {w : Word n | n = 1 ∨ List.ofFn w < List.ofFn (reverseWord w)}

/-- The ordinary generating function of the count. -/
noncomputable def series : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

/-- Russell and Rorabaugh's formula and Barker's four formulas, for the number of reversible
strings. -/
theorem main :
    a 1 = 5 ∧ (∀ n : ℕ, 1 < n → (a n : ℚ) = (((5 : ℚ) ^ n - (5 : ℚ) ^ ((n + 1) / 2)) / 2)) ∧
    (∀ n : ℕ, 4 < n → (a n : ℚ) = 5 * a (n - 1) + 5 * a (n - 2) - 25 * a (n - 3)) ∧
    (((1 - PowerSeries.C 5 * PowerSeries.X) * (1 - PowerSeries.C 5 * PowerSeries.X ^ 2)) * series =
      PowerSeries.C 5 * PowerSeries.X - PowerSeries.C 15 * PowerSeries.X ^ 2 -
        PowerSeries.C 25 * PowerSeries.X ^ 3 + PowerSeries.C 125 * PowerSeries.X ^ 4) ∧
    (∀ n : ℕ, 1 < n → Even n → (a n : ℚ) = (5 : ℚ) ^ (n / 2) * ((5 : ℚ) ^ (n / 2) - 1) / 2) ∧
    (∀ n : ℕ, 1 < n → Odd n → (a n : ℚ) = -5 * ((5 : ℚ) ^ ((n - 1) / 2) - (5 : ℚ) ^ (n - 1)) / 2) := by
  sorry

end OMA.S_oeis_a032088_c2
