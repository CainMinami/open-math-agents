-- corrects: oeis-a163493
import Mathlib

/-!
# A163493: binary strings with as many 00 as 01 factors, counted

Source: https://oeis.org/A163493
Credit: @pankajarm

The entry. A163493 (offset 0), Number of binary strings of length n which have the same number
of 00 and 01 substrings. Data 1, 2, 2, 3, 6, 9, 15, 30, 54, 97, 189, ... G.f. (Richard Stanley,
corrected Apr 29 2011) 1/2/(1-x) + (1+2*x)/2/sqrt((1-x)*(1-2*x)*(1+x+2*x^2)). Conjecture
(R. J. Mathar, Nov 28 2011): the recurrence of the second conjunct below.

Earlier edition. The parent oeis-a163493 (statement credited to @vivanpoddar; its proof is on the
upstream default branch) takes the entry's generating function as the definition of a(n) (`R`, `S`
and `a` below, word for word) and proves Mathar's recurrence for its coefficients. The source
clause it leaves out is the count itself: that the coefficients count the binary strings named in
the entry. The first conjunct below supplies it; the second is the parent's statement word for
word; only the first is new.

What is stated. A binary string of length `n` is a `List Bool` of length `n` (`false` is 0, `true`
is 1). `occ p s` counts the indices `i` with `(s i, s (i+1)) = p`, occurrences overlapping, as in
the site's text. `count n` is the number of strings of length `n` with `occ 00 = occ 01`; for
`n = 0` it is 1 (the empty string), as the entry's a(0) = 1. (1) `count n = a n` for every `n`.
(2) The parent's recurrence, `n ≥ 6`.

Earlier work. No Lean count of these strings was found on the lanes' branches or in the upstream
files read on 2027-01-01; the proof of (1) is new (strings by first letter and statistic
`occ 00 - occ 01`, a linear system over the integers solved by powers of the algebraic series
`U = (1 - x - S)/(2x^2)`, and uniqueness of the system's solution).
-/

namespace OMA.S_oeis_a163493_c2

open PowerSeries

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X + X ^ 2 - 4 * X ^ 3 + 4 * X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A163493: the coefficient of x^n in the generating function of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n
    ((1 - X - 4 * X ^ 3 + (1 + 2 * X) * S)
      * (2 - 4 * X + 2 * X ^ 2 - 8 * X ^ 3 + 8 * X ^ 4 : PowerSeries ℚ)⁻¹)

/-- The number of occurrences of the factor `p` (two consecutive letters) in `s`; occurrences
may overlap. Letters: `false` is 0 and `true` is 1. -/
def occ (p : Bool × Bool) (s : List Bool) : ℕ := (s.zip s.tail).count p

/-- The number of binary strings of length `n` with as many factors 00 as factors 01. -/
noncomputable def count (n : ℕ) : ℕ :=
  Set.ncard {s : List Bool | s.length = n ∧ occ (false, false) s = occ (false, true) s}

theorem main :
    (∀ n : ℕ, (count n : ℚ) = a n) ∧
    (∀ n : ℕ, 6 ≤ n →
      (-(n : ℚ)) * a n + ((n : ℚ) + 2) * a (n - 1) + (3 * (n : ℚ) - 12) * a (n - 2)
        + (-(n : ℚ) + 12) * a (n - 3) + (2 * (n : ℚ) - 18) * a (n - 4)
        + (-12 * (n : ℚ) + 56) * a (n - 5) + (8 * (n : ℚ) - 40) * a (n - 6) = 0) := by
  sorry

end OMA.S_oeis_a163493_c2
