-- corrects: oeis-a288925
import Mathlib

/-!
# A288925: the lengths of the iterates of 00 -> 1000, 10 -> 0001 satisfy Kimberling's recurrence
Source: https://oeis.org/A288925, entry and conjecture by Clark Kimberling (Jun 25 2017).

The entry is named "a(n) = a(n-1) + a(n-2) + 3*a(n-4) - 2*a(n-5) for n >= 5, where a(0) = 2,
a(1) = 4, a(2) = 8, a(3) = 13, a(4) = 26", and its comment says: "Conjecture: a(n) is the number
of letters (0's and 1's) in the n-th iterate of the mapping 00->1000, 10->0001, starting with 00;
see A288226." (The pointer should be A288710 or A288926, the word entries of this mapping; A288226
is another map.) The iterates are those of A288710 and A288926, whose Mathematica programs start
with w(0) = 00, set w(n) = StringReplace[w(n-1), {00 -> 1000, 10 -> 0001}], and tabulate the
lengths of the iterates as A288925. StringReplace reads the word from the left; at each position it
replaces a block 00 or 10 that starts there and continues after the block, and otherwise it keeps
the letter and moves on by one. A288710 and A288926 list the iterates 00, 1000, 00011000,
10000100011000, ...

The earlier statement oeis-a288925 took the printed a(3) = 13 literally and was refuted at n = 3,
where the listed iterate 10000100011000 has 14 letters; the community review of that disproof
(PR 27366) notes that 13 is a typo and that the true lengths 2, 4, 8, 14, 26, 48, ... satisfy
exactly the stated recurrence, so the intended conjecture was not addressed.

How `main` matches the question. `step` is one application of the mapping, read from the left as
StringReplace does (a word is a list of Booleans, the letter 0 being `false` and 1 being `true`),
and `w n` is the n-th iterate starting with 00; both are unchanged from the earlier statement.
`main` has two parts:
* the letter counts satisfy Kimberling's recurrence |w(n+5)| = |w(n+4)| + |w(n+3)| + 3|w(n+1)|
  - 2|w(n)| for every n ≥ 0, which is the conjecture "the lengths follow this recurrence";
* `a`, the recurrence of the entry's name with the misprinted initial value a(3) = 13 replaced by
  14, equals the number of letters of `w n` for every n ≥ 0 (offset 0, as in the entry).
The only change to the entry is a(3) = 14. It is a misprint because A288710 and A288926 list the
14-letter third iterate 10000100011000, their programs compute Table[StringLength[w[n]],
{n, 0, 30}] and label it A288925, and with 14 the recurrence reproduces these lengths. With 13
the printed data are 2, 4, 8, 13, 26, 47, 89, ..., wrong from n = 3 on, while the true lengths
are 2, 4, 8, 14, 26, 48, 90, 164, ...
Values are integers because the recurrence has a subtraction.

Prior work: Clark Kimberling (entry, data and conjecture, 2017); the community review of PR 27366
(the typo and the corrected reading); A. Ashburn, "Iterated string replacements from 00: limits,
discrepancy bounds and lengths in conjectures of Kimberling", Zenodo 10.5281/zenodo.23407381
(2026), which treats this map (M40) with a token morphism and records this conjecture as false at
n = 3 only, without stating the corrected recurrence. No public proof of the corrected statement
was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a288925_c2

/-- A288925 with the misprinted initial value corrected: a(n) = a(n-1) + a(n-2) + 3a(n-4) - 2a(n-5)
for n ≥ 5, with a(0..4) = 2, 4, 8, 14, 26 (the entry prints a(3) = 13). -/
def a : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | 3 => 14
  | 4 => 26
  | n + 5 => a (n + 4) + a (n + 3) + 3 * a (n + 1) - 2 * a n

/-- One application of the mapping 00 -> 1000, 10 -> 0001 (StringReplace, read from the left). -/
def step : List Bool → List Bool
  | false :: false :: rest => true :: false :: false :: false :: step rest
  | true :: false :: rest => false :: false :: false :: true :: step rest
  | x :: rest => x :: step rest
  | [] => []

/-- The n-th iterate of the mapping, starting with 00. -/
def w : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => step (w n)

/-- Kimberling's conjecture, with a(3) = 14: the numbers of letters of the iterates satisfy
|w(n+5)| = |w(n+4)| + |w(n+3)| + 3|w(n+1)| - 2|w(n)| for all n ≥ 0, and a(n) is the number of
letters of the n-th iterate for all n ≥ 0. -/
theorem main :
    (∀ n : ℕ, ((w (n + 5)).length : ℤ) =
      (w (n + 4)).length + (w (n + 3)).length + 3 * (w (n + 1)).length - 2 * (w n).length) ∧
    ∀ n : ℕ, a n = ((w n).length : ℤ) := by
  sorry

end OMA.S_oeis_a288925_c2
