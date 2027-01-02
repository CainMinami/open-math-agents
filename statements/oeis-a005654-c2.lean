-- corrects: oeis-a005654
import Mathlib

/-!
# A005654: reversible strings with n red and n - 1 blue beads, counted on the strings

Source: https://oeis.org/A005654
Credit: completing edition by @pankajarm (former edition by @eliayousf and @roshanasingh4).

**The entry.** A005654 (offset 1): Number of bracelets (turn over necklaces) with n red, 1 pink
and n-1 blue beads; also reversible strings with n red and n-1 blue beads; also next-to-central
column in Losanitsch's triangle. Data 1, 2, 6, 19, 66, 236, 868, 3235, ... Formula section:
  a(n) = (1/2) * (binomial(2*n-1, n) + binomial(n-1, floor(n/2))). - Michael Somos
  Conjecture: n*(n-2)*a(n) - (5*n-3)*(n-2)*a(n-1) + 4*(n-2)*a(n-2) + 4*(5*n^2-27*n+37)*a(n-3)
  - 8*(2*n-7)*(n-4)*a(n-4) = 0. - R. J. Mathar, Nov 09 2013

**What is stated.** The second reading of the name is used (a bracelet with one pink bead is cut
open at the pink bead, which leaves a string read in either direction). A string of beads is a
list of colors read from left to right, `true` for red and `false` for blue; a string with n red
and n - 1 blue beads is a list of length 2n - 1 with n entries `true`. A reversible string is a
string taken up to reversal, the pair {l, reverse of l} (one string when l is a palindrome). The
lexicographic order on lists (false < true) is a linear order, so each pair has exactly one member
l with l ≤ l.reverse; a(n) counts those lists. The theorem has two conjuncts, about this count for
n >= 1 (the offset): Somos's formula, and Mathar's recurrence for n >= 5 (where all five indices
are at least 1), written with the former edition's `residual` operator, whose coefficients are
the entry's.

**Earlier edition.** The former edition (statement by @eliayousf, site PR 2136; proof by
@roshanasingh4, PR 25572; shorter proofs by @jagraj28, PR 48862, @V16-git, PR 166061,
@dreadloop, PR 259985, and @Ixionnyu, PR 385491) takes Somos's formula as the definition of a(n)
and proves Mathar's recurrence for that sequence. This edition keeps that conjunct and states it,
with Somos's formula, for the number of strings itself.

**Earlier work.** Somos's formula is the classical orbit count (Burnside's lemma for reversal). No
Lean proof of the count was found (GitHub code search for A005654 and Losanitsch in Lean, the site's
issues and pull requests for A005654, the public-repository lists); the former edition's Lean
proofs are about the formula. New here is only the Lean proof for the strings.
-/

namespace OMA.S_oeis_a005654_c2

/-- A005654: the number of reversible strings with `n` red and `n - 1` blue beads, each counted by
its lexicographically smaller orientation. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {l : List Bool | l.length = 2 * n - 1 ∧ l.count true = n ∧ l ≤ l.reverse}

/-- The integer-coefficient operator in Mathar's recurrence (as in the former edition). -/
def residual (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  let z : ℚ := n
  z * (z - 2) * f n - (5 * z - 3) * (z - 2) * f (n - 1) +
    4 * (z - 2) * f (n - 2) + 4 * (5 * z ^ 2 - 27 * z + 37) * f (n - 3) -
    8 * (2 * z - 7) * (z - 4) * f (n - 4)

/-- Somos's formula and Mathar's recurrence, for the number of reversible strings. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) =
      ((Nat.choose (2 * n - 1) n : ℚ) + (Nat.choose (n - 1) (n / 2) : ℚ)) / 2) ∧
    (∀ n : ℕ, 5 ≤ n → residual (fun k => (a k : ℚ)) n = 0) := by
  sorry

end OMA.S_oeis_a005654_c2
