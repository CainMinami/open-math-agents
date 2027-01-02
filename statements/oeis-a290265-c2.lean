-- corrects: oeis-a290265
import Mathlib

/-!
# A290265: non-palindromic Motzkin paths, the entry's formula and Mathar's recurrence

Source: https://oeis.org/A290265
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A290265 (offset 0), The number of non-palindromic Motzkin paths of length n;
data 0, 0, 0, 2, 4, 16, 38, 114, 288, 800, 2092, 5702, ... (R. J. Mathar, Jul 25 2017).
Comments: Non-palindromic means, there is at least one step of the n (say, the s-th) which does
not match the (n-s+1)st step. Not matching means, if the s-th step is U, the (n-s+1)st step is not
D, or if the s-th step is F (sometimes also denoted H), the (n-s+1)st step is not F.
Formula section:
  a(n) = A001006(n)-A005773(1+floor(n/2)).
  Conjecture: -(16*n-47)*(n+2)*(n+1)*a(n) -(n+1)*(9*n^2-167*n+188)*a(n-1)
  +n*(139*n^2-450*n+59)*a(n-2) +(n-1)*(187*n^2-1619*n+2250)*a(n-3)
  -(n-2)*(97*n^2+346*n-2255)*a(n-4) +(-311*n^3+2398*n^2-5779*n+4112)*a(n-5)
  +3*(-153*n^3+1458*n^2-4361*n+4348)*a(n-6) -3*(n-6)*(169*n^2-1152*n+1799)*a(n-7)
  -9*(n-6)*(n-7)*(23*n-82)*a(n-8) = 0.

**The paths.** A Motzkin path of length n goes from (0,0) to (n,0) with steps U = (1,1),
H = F = (1,0) and D = (1,-1) and never goes below the x-axis. Step s matches step n-s+1 when
they are U and D, D and U, or H and H; the path is palindromic when every step matches its
mirror step, that is when the path is its own mirror image (read backwards with U and D
swapped). For odd n the middle step is its own mirror step, so it must be H.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is
not allowed). `mirrorStep` swaps U and D and keeps H; `IsPalindromic p` says
`p.reverse.map mirrorStep = p`, which says that for every s the s-th step of `p` is
`mirrorStep` of its (n-s+1)-st step, that is, matches it. `a n` is the number of lists `p` of length n with
`IsMotzkin 0 p` and not `IsPalindromic p` (a finite set). The data agree (a Python enumeration
of the same definitions gives 0, 0, 0, 2, 4, 16, 38, 114, 288, 800, 2092, 5702).
For the power series T, m, B of the former edition (T^2 = 1 - 2x - 3x^2 with constant term 1,
2x^2 m = 1 - x - T, the g.f. of A001006, and 2(1 - 3x) B = 1 - 3x + T, the g.f. of A005773 with
offset 0), the theorem has two conjuncts:
(i) the entry's formula for the count: a(n) = [x^n] m - [x^(1 + floor(n/2))] B for every n;
(ii) Mathar's recurrence for the count for every n >= 8, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar, site PR 29837; proof by
@caa1982, site PR 34714, shortened by @oneski in PR 221681; other proof PRs 32066 by @Salofe and
34716 by @ivillar) takes the entry's formula as the definition of a(n) and proves the recurrence
for that sequence of rationals. This edition keeps that recurrence (conjunct (ii)), states it for
the count of the entry's name, and adds (i), which proves the entry's formula for the count.

**Earlier work.** The formula is in the entry (R. J. Mathar). Motzkin paths and their g.f. are
classical (OEIS A001006); lattice paths including Motzkin paths are formalized in
google-deepmind's formal-papers libraries (PaperLib.Combinatorics.LatticePath). No Lean proof
that the number of non-palindromic Motzkin paths is given by the entry's formula was found
(GitHub code search for A290265 and for palindromic Motzkin paths, the site's issues and pull
requests with their bodies, the public-repository lists). New here is only the Lean proof of
(i), and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a290265_c2

open PowerSeries

/-- The steps of a Motzkin path: U = (1,1), H = (1,0), D = (1,-1). -/
inductive Step
  | U
  | H
  | D
  deriving DecidableEq

/-- `IsMotzkin h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D step from height 0 would go below the axis. -/
def IsMotzkin : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsMotzkin (h + 1) p
  | h, Step.H :: p => IsMotzkin h p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsMotzkin h p

/-- The step that matches a step: U and D are swapped, H is kept. -/
def mirrorStep : Step → Step
  | Step.U => Step.D
  | Step.H => Step.H
  | Step.D => Step.U

/-- `IsPalindromic p`: every step of `p` matches its mirror step, that is, `p` read backwards
with U and D swapped is `p` again. -/
def IsPalindromic (p : List Step) : Prop := p.reverse.map mirrorStep = p

/-- A290265: the number of non-palindromic Motzkin paths of length n. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ ¬ IsPalindromic p}

/-- The entry's formula and Mathar's recurrence, for the number of paths itself. -/
theorem main : ∀ T m B : ℚ⟦X⟧, T ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 T = 1 →
    2 * X ^ 2 * m = 1 - X - T →
    2 * (1 - 3 * X) * B = 1 - 3 * X + T →
    (∀ n : ℕ, (a n : ℚ) = coeff n m - coeff (1 + n / 2) B) ∧
    (∀ n : ℕ, 8 ≤ n →
      (94 + 109 * (n : ℚ) - (n : ℚ) ^ 2 - 16 * (n : ℚ) ^ 3) * (a n : ℚ) + (-188 - 21 * (n : ℚ) + 158 * (n : ℚ) ^ 2 - 9 * (n : ℚ) ^ 3) * (a (n - 1) : ℚ) +
        (59 * (n : ℚ) - 450 * (n : ℚ) ^ 2 + 139 * (n : ℚ) ^ 3) * (a (n - 2) : ℚ) + (-2250 + 3869 * (n : ℚ) - 1806 * (n : ℚ) ^ 2 + 187 * (n : ℚ) ^ 3) * (a (n - 3) : ℚ) +
        (-4510 + 2947 * (n : ℚ) - 152 * (n : ℚ) ^ 2 - 97 * (n : ℚ) ^ 3) * (a (n - 4) : ℚ) + (4112 - 5779 * (n : ℚ) + 2398 * (n : ℚ) ^ 2 - 311 * (n : ℚ) ^ 3) * (a (n - 5) : ℚ) +
        (13044 - 13083 * (n : ℚ) + 4374 * (n : ℚ) ^ 2 - 459 * (n : ℚ) ^ 3) * (a (n - 6) : ℚ) + (32382 - 26133 * (n : ℚ) + 6498 * (n : ℚ) ^ 2 - 507 * (n : ℚ) ^ 3) * (a (n - 7) : ℚ) +
        (30996 - 18288 * (n : ℚ) + 3429 * (n : ℚ) ^ 2 - 207 * (n : ℚ) ^ 3) * (a (n - 8) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a290265_c2
