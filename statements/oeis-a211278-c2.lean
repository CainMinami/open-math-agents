-- corrects: oeis-a211278
import Mathlib

/-!
# A211278: words over {1, 2, 3} with as many factors 11 as factors 23, counted

Source: https://oeis.org/A211278
Credit: @pankajarm

The entry. A211278 (offset 0), a(n) is the number of n-lettered words in the alphabet {1, 2, 3}
with as many occurrences of the substring (consecutive subword) [1, 1] as of [2, 3]. Data 1, 3, 7,
16, 38, 95, 248, 668, 1838, ... G.f. (1 + sqrt((1 + x)/(1 - 3*x)))/(1 - x)^2/2. Conjecture
(R. J. Mathar, Jun 09 2013): the recurrence of the second conjunct below.

Earlier edition. The parent oeis-a211278 (statement credited to @vivanpoddar; its proof is on the
upstream default branch) takes the entry's generating function as the definition of a(n) (`R`, `S`
and `a` below, word for word) and proves Mathar's recurrence for its coefficients. The source
clause it leaves out is the count itself: that the coefficients count the words named in the
entry. The first conjunct below supplies it; the second is the parent's statement word for word;
only the first is new.

What is stated. A word of length `n` over {1, 2, 3} is a `List ℕ` of length `n` whose letters are
1, 2 or 3. `occ p s` counts the indices `i` with `(s i, s (i+1)) = p`, occurrences overlapping, as
in the site's text (consecutive subwords). `count n` is the number of words of length `n` with
`occ 11 = occ 23`; for `n = 0` it is 1 (the empty word), as the entry's a(0) = 1. (1) `count n =
a n` for every `n`. (2) The parent's recurrence, `n ≥ 4`.

Earlier work. No Lean count of these words was found on the lanes' branches or in the upstream
files read on 2027-01-01; the proof of (1) is new (words by first letter and statistic
`occ 11 - occ 23`, a linear system over the integers solved by powers of two algebraic series,
and uniqueness of the system's solution).
-/

namespace OMA.S_oeis_a211278_c2

open PowerSeries

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - 3 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A211278: the coefficient of x^n in the generating function of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n
    ((1 - 3 * X + S)
      * (2 - 10 * X + 14 * X ^ 2 - 6 * X ^ 3 : PowerSeries ℚ)⁻¹)

/-- The number of occurrences of the factor `p` (two consecutive letters) in `s`; occurrences
may overlap. -/
def occ (p : ℕ × ℕ) (s : List ℕ) : ℕ := (s.zip s.tail).count p

/-- The number of words of length `n` over the alphabet {1, 2, 3} with as many factors 11 as
factors 23. -/
noncomputable def count (n : ℕ) : ℕ :=
  Set.ncard {s : List ℕ | s.length = n ∧ (∀ c ∈ s, c = 1 ∨ c = 2 ∨ c = 3) ∧
    occ (1, 1) s = occ (2, 3) s}

theorem main :
    (∀ n : ℕ, (count n : ℚ) = a n) ∧
    (∀ n : ℕ, 4 ≤ n →
      (n : ℚ) * a n + (-4 * (n : ℚ)) * a (n - 1) + (2 * (n : ℚ) + 6) * a (n - 2)
        + (4 * (n : ℚ) - 12) * a (n - 3) + (-3 * (n : ℚ) + 6) * a (n - 4) = 0) := by
  sorry

end OMA.S_oeis_a211278_c2
